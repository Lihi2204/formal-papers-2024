module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Order.LiminfLimsup
public import Papers.arxiv_2403_00838.CompressiveMinimizer

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Sharp-Interface Functionals, Piecewise-Constant Spaces, and $\Gamma$-Convergence Definitions

This module defines topological $\Gamma$-convergence (`GammaConverges`), the piecewise-constant
and piecewise-affine spaces `PC(0, λ)` and `PC¹(0, λ)` with their `L¹`-invariant discontinuity
count `#D`, and the rescaled and sharp-interface energy functionals `I_ε` (`\label{eq7}`), `I`
(`\label{eq9}`), `V_ε` (`\label{eq10}`), and `V` (`\label{eq11}`) from Section 3 of
Healey, Paroni, and Rosakis (`arXiv:2403.00838`).

## Main declarations

* `Papers.«arxiv-2403.00838».GammaConverges`: sequential $\Gamma$-convergence (`liminf` and
  recovery-sequence `limsup` inequalities) on a topological space.
* `Papers.«arxiv-2403.00838».L1Interval`: canonical Lebesgue space `L¹(0, λ)`.
* `Papers.«arxiv-2403.00838».jumpSet`, `Papers.«arxiv-2403.00838».jumpCount`,
  `Papers.«arxiv-2403.00838».IsPiecewiseConstantOnInterval`,
  `Papers.«arxiv-2403.00838».IsPiecewiseAffineOnInterval`: discontinuity set, jump count `#D`,
  `PC(0, λ)`, and `PC¹(0, λ)`.
* `Papers.«arxiv-2403.00838».rescaledFreeBarEnergy`,
  `Papers.«arxiv-2403.00838».sharpFreeBarEnergy`: functionals `I_ε` (`\label{eq7}`) and `I`
  (`\label{eq9}`).
* `Papers.«arxiv-2403.00838».rescaledFoundationEnergy`,
  `Papers.«arxiv-2403.00838».sharpFoundationEnergy`: functionals `V_ε` (`\label{eq10}`) and `V`
  (`\label{eq11}`).

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{eq7}` and `\label{eq9}`: `rescaledFreeBarEnergy`, `sharpFreeBarEnergy`,
  `IsPiecewiseConstantOnInterval`, `jumpCount`.
* Section 3, `\label{eq10}` and `\label{eq11}`: `rescaledFoundationEnergy`,
  `sharpFoundationEnergy`, `IsPiecewiseAffineOnInterval`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-! ### Sequential $\Gamma$-Convergence -/

/-- Sequential $\Gamma$-convergence of a family `F ε : X → EReal` as `ε → 0⁺` to `F₀ : X → EReal`
on a topological space `X` (Section 3, Propositions 2 and 3). -/
def GammaConverges {X : Type*} [TopologicalSpace X]
    (F : ℝ → X → EReal) (F₀ : X → EReal) : Prop :=
  (∀ (u : X) (ε : ℕ → ℝ) (uSeq : ℕ → X),
    (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) → Tendsto uSeq atTop (𝓝 u) →
      F₀ u ≤ liminf (fun n ↦ F (ε n) (uSeq n)) atTop) ∧
  (∀ (u : X) (ε : ℕ → ℝ),
    (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      ∃ uSeq : ℕ → X, Tendsto uSeq atTop (𝓝 u) ∧
        limsup (fun n ↦ F (ε n) (uSeq n)) atTop ≤ F₀ u)

/-! ### Lebesgue Space `L¹(0, λ)`, Jump Count `#D`, `PC(0, λ)`, and `PC¹(0, λ)` -/

/-- The Lebesgue space `L¹(0, λ)` on `(0, λ)`. -/
abbrev L1Interval (lam : ℝ) : Type :=
  Lp ℝ 1 (volume.restrict (Ioo 0 lam))

/-- The essential discontinuity set `D(u) ⊂ (0, λ)` of `u : ℝ → ℝ`: interior points `y ∈ (0, λ)`
having no neighborhood `(max 0 (y - δ), min λ (y + δ))` on which `u` is a.e.-constant. -/
def jumpSet (lam : ℝ) (u : ℝ → ℝ) : Set ℝ :=
  { y ∈ Ioo 0 lam | ∀ δ > 0, ¬∃ c : ℝ,
      u =ᵐ[volume.restrict (Ioo (max 0 (y - δ)) (min lam (y + δ)))] fun _ ↦ c }

/-- The number of discontinuities `#D(u)` of `u` on `(0, λ)`. -/
def jumpCount (lam : ℝ) (u : ℝ → ℝ) : ℕ :=
  (jumpSet lam u).ncard

/-- Unfolding identity for `jumpSet`. -/
theorem jumpSet_def (lam : ℝ) (u : ℝ → ℝ) :
    jumpSet lam u = { y ∈ Ioo 0 lam | ∀ δ > 0, ¬∃ c : ℝ,
      u =ᵐ[volume.restrict (Ioo (max 0 (y - δ)) (min lam (y + δ)))] fun _ ↦ c } := rfl

/-- Unfolding identity for `jumpCount`. -/
theorem jumpCount_def (lam : ℝ) (u : ℝ → ℝ) :
    jumpCount lam u = (jumpSet lam u).ncard := rfl

/-- Membership in `PC(0, λ)`: `u` is a.e.-constant on each open subinterval of a finite
strictly increasing partition `0 = t₀ < t₁ < ⋯ < tₘ = λ`. -/
def IsPiecewiseConstantOnInterval (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (c : Fin m → ℝ),
    0 < m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = lam ∧
    ∀ i : Fin m, u =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))] fun _ ↦ c i

/-- Membership in `PC¹(0, λ)`: `h ∈ H¹(0, λ)` has weak derivative `h' ∈ PC(0, λ)`. -/
def IsPiecewiseAffineOnInterval (lam : ℝ) (h : H1Interval lam) : Prop :=
  IsPiecewiseConstantOnInterval lam (TauCeti.W1p.gradient h)

/-- A.e.-invariance of `jumpSet` on `(0, λ)`. -/
theorem jumpSet_congr_ae {lam : ℝ} {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioo 0 lam)] v) :
    jumpSet lam u = jumpSet lam v := by
  ext y
  simp only [jumpSet, mem_ofPred_eq]
  refine and_congr_right fun _ ↦ forall₂_congr fun δ _ ↦ not_congr ?_
  have hsub : Ioo (max 0 (y - δ)) (min lam (y + δ)) ⊆ Ioo 0 lam := fun x hx ↦
    ⟨lt_of_le_of_lt (le_max_left 0 _) hx.1, lt_of_lt_of_le hx.2 (min_le_left lam _)⟩
  have hrest := ae_restrict_of_ae_restrict_of_subset hsub huv
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, EventuallyEq.trans (EventuallyEq.symm hrest) hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, EventuallyEq.trans hrest hc⟩⟩

/-- A.e.-invariance of `jumpCount` on `(0, λ)`. -/
theorem jumpCount_congr_ae {lam : ℝ} {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioo 0 lam)] v) :
    jumpCount lam u = jumpCount lam v := by
  rw [jumpCount, jumpCount, jumpSet_congr_ae huv]

/-- A.e.-invariance of `IsPiecewiseConstantOnInterval` on `(0, λ)`. -/
theorem isPiecewiseConstantOnInterval_congr_ae {lam : ℝ} {u v : ℝ → ℝ}
    (huv : u =ᵐ[volume.restrict (Ioo 0 lam)] v) :
    IsPiecewiseConstantOnInterval lam u ↔ IsPiecewiseConstantOnInterval lam v := by
  refine exists₃_congr fun m t c ↦ and_congr_right fun _ ↦ and_congr_right fun ht ↦
    and_congr_right fun ht0 ↦ and_congr_right fun htm ↦ forall_congr' fun i ↦ ?_
  have hsub : Ioo (t i.castSucc) (t i.succ) ⊆ Ioo 0 lam := by
    intro x hx
    have h0 : 0 ≤ t i.castSucc := ht0 ▸ ht.monotone (Fin.zero_le _)
    have hm : t i.succ ≤ lam := htm ▸ ht.monotone (Fin.le_last _)
    exact ⟨lt_of_le_of_lt h0 hx.1, lt_of_lt_of_le hx.2 hm⟩
  have hrest := ae_restrict_of_ae_restrict_of_subset hsub huv
  exact ⟨fun hu ↦ EventuallyEq.trans (EventuallyEq.symm hrest) hu,
    fun hv ↦ EventuallyEq.trans hrest hv⟩

private lemma exists_cell_of_strictMono {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    {y : ℝ} (hy0 : t 0 < y) (hym : y < t (Fin.last m)) (hnot : ∀ j : Fin (m + 1), y ≠ t j) :
    ∃ i : Fin m, y ∈ Ioo (t i.castSucc) (t i.succ) := by
  induction m with
  | zero =>
    exfalso
    have h0l : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0l] at hy0
    linarith
  | succ m' ih =>
    let last' : Fin (m' + 1) := Fin.last m'
    by_cases hlt : y < t last'.castSucc
    · let t' : Fin (m' + 1) → ℝ := fun j ↦ t j.castSucc
      have ht' : StrictMono t' := fun a b hab ↦ ht hab
      have hlast_eq : t' (Fin.last m') = t last'.castSucc := rfl
      obtain ⟨i', hi'⟩ := ih ht' hy0 (hlast_eq ▸ hlt) (fun j ↦ hnot j.castSucc)
      exact ⟨i'.castSucc, hi'⟩
    · have hgt : t last'.castSucc < y :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnot last'.castSucc))
      have hlast_succ : last'.succ = Fin.last (m' + 1) := Fin.succ_last m'
      exact ⟨Fin.last m', ⟨hgt, hlast_succ ▸ hym⟩⟩

/-- Every point of `jumpSet lam u` for a piecewise-constant function on `t : Fin (m + 1) → ℝ`
must be one of the interior partition points `t 1, …, t (m - 1)`. -/
theorem jumpSet_subset_interior_breakpoints {lam : ℝ} {u : ℝ → ℝ}
    {m : ℕ} {t : Fin (m + 1) → ℝ} {c : Fin m → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (htm : t (Fin.last m) = lam)
    (hu : ∀ i : Fin m, u =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))] fun _ ↦ c i) :
    jumpSet lam u ⊆
      Set.range (fun i : Fin (m - 1) ↦ t ⟨i.1 + 1, by omega⟩) := by
  intro y hy
  rcases hy with ⟨hyI, hyjump⟩
  by_contra hnot
  have hnot_eq : ∀ j : Fin (m + 1), y ≠ t j := by
    intro j hj
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
    · linarith [hyI.1, ht0]
    · by_cases hk : k.1 = m - 1
      · have hlast : k.succ = Fin.last m := by
          ext; simp [Fin.last]; omega
        rw [hlast, htm] at hj
        linarith [hyI.2]
      · refine hnot ⟨⟨k.1, by omega⟩, ?_⟩
        simpa [Fin.succ] using hj.symm
  obtain ⟨i, hi⟩ := exists_cell_of_strictMono ht (ht0 ▸ hyI.1) (htm ▸ hyI.2) hnot_eq
  set δ : ℝ := min (y - t i.castSucc) (t i.succ - y)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hi.1) (sub_pos.mpr hi.2)
  refine hyjump δ hδ ⟨c i, ?_⟩
  have hsub : Ioo (max 0 (y - δ)) (min lam (y + δ)) ⊆ Ioo (t i.castSucc) (t i.succ) := by
    intro x hx
    refine ⟨?_, ?_⟩
    · have h1 : t i.castSucc ≤ y - δ := by
        have := min_le_left (y - t i.castSucc) (t i.succ - y)
        linarith
      exact lt_of_le_of_lt (h1.trans (le_max_right 0 _)) hx.1
    · have h2 : y + δ ≤ t i.succ := by
        have := min_le_right (y - t i.castSucc) (t i.succ - y)
        linarith
      exact lt_of_lt_of_le hx.2 ((min_le_right lam _).trans h2)
  exact ae_restrict_of_ae_restrict_of_subset hsub (hu i)

/-- Every interior breakpoint `t (i + 1)` with `c i ≠ c (i + 1)` belongs to `jumpSet lam u`. -/
theorem mem_jumpSet_of_adjacent_ne {lam : ℝ} {u : ℝ → ℝ}
    {m : ℕ} {t : Fin (m + 1) → ℝ} {c : Fin m → ℝ}
    (ht : StrictMono t) (ht0 : t 0 = 0) (htm : t (Fin.last m) = lam)
    (hu : ∀ i : Fin m, u =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))] fun _ ↦ c i)
    (i : Fin (m - 1))
    (hne : c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩) :
    t ⟨i.1 + 1, by omega⟩ ∈ jumpSet lam u := by
  set y : ℝ := t ⟨i.1 + 1, by omega⟩
  have h0_lt : (0 : Fin (m + 1)) < ⟨i.1 + 1, by omega⟩ :=
    Fin.mk_lt_mk.mpr (Nat.zero_lt_succ _)
  have h_lt_last : (⟨i.1 + 1, by omega⟩ : Fin (m + 1)) < Fin.last m :=
    Fin.mk_lt_mk.mpr (by omega)
  have hyI : y ∈ Ioo 0 lam := ⟨ht0 ▸ ht h0_lt, htm ▸ ht h_lt_last⟩
  refine ⟨hyI, fun δ hδ ⟨val, hval⟩ ↦ ?_⟩
  let iL : Fin m := ⟨i.1, by omega⟩
  let iR : Fin m := ⟨i.1 + 1, by omega⟩
  have hyL : y = t iL.succ := rfl
  have hyR : y = t iR.castSucc := rfl
  set δ' : ℝ := min δ (min (y - t iL.castSucc) (t iR.succ - y))
  have hδ' : 0 < δ' := by
    refine lt_min hδ (lt_min ?_ ?_)
    · rw [hyL]; exact sub_pos.mpr (ht iL.castSucc_lt_succ)
    · rw [hyR]; exact sub_pos.mpr (ht iR.castSucc_lt_succ)
  have hsubL : Ioo (y - δ') y ⊆ Ioo (t iL.castSucc) (t iL.succ) := by
    intro x hx
    refine ⟨?_, hyL ▸ hx.2⟩
    have h1 : t iL.castSucc ≤ y - δ' := by
      have := (min_le_right δ _).trans (min_le_left (y - t iL.castSucc) (t iR.succ - y))
      linarith
    exact lt_of_le_of_lt h1 hx.1
  have hsubR : Ioo y (y + δ') ⊆ Ioo (t iR.castSucc) (t iR.succ) := by
    intro x hx
    refine ⟨hyR ▸ hx.1, ?_⟩
    have h2 : y + δ' ≤ t iR.succ := by
      have := (min_le_right δ _).trans (min_le_right (y - t iL.castSucc) (t iR.succ - y))
      linarith
    exact lt_of_lt_of_le hx.2 h2
  have hsubW_L : Ioo (y - δ') y ⊆ Ioo (max 0 (y - δ)) (min lam (y + δ)) := by
    intro x hx
    have h0_le : 0 ≤ y - δ' := by
      have h0_iL : 0 ≤ t iL.castSucc := ht0 ▸ ht.monotone (Fin.zero_le _)
      have h1 : t iL.castSucc ≤ y - δ' := by
        have := (min_le_right δ _).trans (min_le_left (y - t iL.castSucc) (t iR.succ - y))
        linarith
      linarith
    have hd_le : y - δ ≤ y - δ' := by
      have := min_le_left δ (min (y - t iL.castSucc) (t iR.succ - y))
      linarith
    refine ⟨lt_of_le_of_lt (max_le h0_le hd_le) hx.1, ?_⟩
    exact lt_of_lt_of_le hx.2 (le_min hyI.2.le (by linarith))
  have hsubW_R : Ioo y (y + δ') ⊆ Ioo (max 0 (y - δ)) (min lam (y + δ)) := by
    intro x hx
    have htop_lam : y + δ' ≤ lam := by
      have h2 : y + δ' ≤ t iR.succ := by
        have := (min_le_right δ _).trans (min_le_right (y - t iL.castSucc) (t iR.succ - y))
        linarith
      have h_last : t iR.succ ≤ lam := htm ▸ ht.monotone (Fin.le_last _)
      linarith
    have hd_le : y + δ' ≤ y + δ := by
      have := min_le_left δ (min (y - t iL.castSucc) (t iR.succ - y))
      linarith
    refine ⟨lt_of_le_of_lt (max_le hyI.1.le (by linarith)) hx.1, ?_⟩
    exact lt_of_lt_of_le hx.2 (le_min htop_lam hd_le)
  have hL1 := ae_restrict_of_ae_restrict_of_subset hsubL (hu iL)
  have hL2 := ae_restrict_of_ae_restrict_of_subset hsubW_L hval
  have hR1 := ae_restrict_of_ae_restrict_of_subset hsubR (hu iR)
  have hR2 := ae_restrict_of_ae_restrict_of_subset hsubW_R hval
  have hneL : NeZero (volume.restrict (Ioo (y - δ') y)) := by
    refine ⟨fun h0 ↦ ?_⟩
    have hv := congrArg (· Set.univ) h0
    simp [Real.volume_Ioo] at hv
    linarith
  have hneR : NeZero (volume.restrict (Ioo y (y + δ'))) := by
    refine ⟨fun h0 ↦ ?_⟩
    have hv := congrArg (· Set.univ) h0
    simp [Real.volume_Ioo] at hv
    linarith
  have hcL : c iL = val :=
    (Filter.Eventually.exists (EventuallyEq.trans (EventuallyEq.symm hL1) hL2)).choose_spec
  have hcR : c iR = val :=
    (Filter.Eventually.exists (EventuallyEq.trans (EventuallyEq.symm hR1) hR2)).choose_spec
  exact hne (hcL.trans hcR.symm)

/-! ### Rescaled and Sharp-Interface Energy Functionals (`\label{eq7}`–`\label{eq11}`) -/

/-- Rescaled free-bar energy functional `I_ε[H] := ε⁻¹ E_ε[H]` (`\label{eq7}`) on `L¹(0, λ)`. -/
def rescaledFreeBarEnergy (W : ℝ → ℝ) (eps lam : ℝ) (H : L1Interval lam) : EReal := by
  classical
  exact if h : 0 < eps ∧ ∃ u : H1Interval lam,
      (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] H ∧
      IsAdmissibleFreeBar lam u then
    ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
      ((eps / 2) * (TauCeti.W1p.gradient h.2.choose y) ^ 2 +
        (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value h.2.choose y))) : EReal)
  else
    ⊤

/-- Unfolding identity for `rescaledFreeBarEnergy`. -/
theorem rescaledFreeBarEnergy_def (W : ℝ → ℝ) (eps lam : ℝ) (H : L1Interval lam) :
    rescaledFreeBarEnergy W eps lam H = by
      classical
      exact if h : 0 < eps ∧ ∃ u : H1Interval lam,
          (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] H ∧
          IsAdmissibleFreeBar lam u then
        ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
          ((eps / 2) * (TauCeti.W1p.gradient h.2.choose y) ^ 2 +
            (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value h.2.choose y))) : EReal)
      else
        ⊤ := rfl

/-- Evaluation of `rescaledFreeBarEnergy` on a given `u : H1Interval lam` and `H : L1Interval lam`
with `u = H` a.e. on `(0, λ)`. -/
theorem rescaledFreeBarEnergy_eq_of_w1p (W : ℝ → ℝ) {eps lam : ℝ} (heps : 0 < eps)
    (u : H1Interval lam) (H : L1Interval lam)
    (huH : (TauCeti.W1p.value u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] H)
    (hadm : IsAdmissibleFreeBar lam u) :
    rescaledFreeBarEnergy W eps lam H =
      ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
        ((eps / 2) * (TauCeti.W1p.gradient u y) ^ 2 +
          (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.value u y))) : EReal) := by
  classical
  have hex : 0 < eps ∧ ∃ v : H1Interval lam,
      (TauCeti.W1p.value v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 lam)] H ∧
      IsAdmissibleFreeBar lam v := ⟨heps, u, huH, hadm⟩
  unfold rescaledFreeBarEnergy
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hu_eq : hex.2.choose = u :=
    TauCeti.W1p.ext_value (Lp.ext (EventuallyEq.trans hex.2.choose_spec.1 (EventuallyEq.symm huH)))
  rw [hu_eq]

/-- Sharp-interface limit functional `I[H]` (`\label{eq9}`) on `L¹(0, λ)`. -/
def sharpFreeBarEnergy (W : ℝ → ℝ) (lam : ℝ) (H : L1Interval lam) : EReal := by
  classical
  exact if IsPiecewiseConstantOnInterval lam H ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam), H y = 0 ∨ H y = 1) ∧
      (∫ y in (0 : ℝ)..lam, H y) = 1 then
    ((surfaceEnergyConst W * (jumpCount lam H : ℝ) : ℝ) : EReal)
  else
    ⊤

/-- Unfolding identity for `sharpFreeBarEnergy`. -/
theorem sharpFreeBarEnergy_def (W : ℝ → ℝ) (lam : ℝ) (H : L1Interval lam) :
    sharpFreeBarEnergy W lam H = by
      classical
      exact if IsPiecewiseConstantOnInterval lam H ∧
          (∀ᵐ y ∂volume.restrict (Ioo 0 lam), H y = 0 ∨ H y = 1) ∧
          (∫ y in (0 : ℝ)..lam, H y) = 1 then
        ((surfaceEnergyConst W * (jumpCount lam H : ℝ) : ℝ) : EReal)
      else
        ⊤ := rfl

/-- Rescaled foundation-coupled energy functional `V_ε[h] := ε⁻¹ U_ε[h]` (`\label{eq10}`) on
`H¹(0, λ)`. -/
def rescaledFoundationEnergy (W : ℝ → ℝ) (eps mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) : EReal := by
  classical
  exact if hex : 0 < eps ∧ ∃ w : H2Interval lam,
      TauCeti.Wkp.firstOrder 1 w = h ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 < TauCeti.W1p.gradient h y) ∧
      TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1 then
    ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
      ((eps / 2) * (TauCeti.Wkp.iteratedGradient 1 hex.2.choose y 1) ^ 2 +
        (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.gradient h y) +
        (mu * TauCeti.W1p.gradient h y / 2) *
          (y - lam * TauCeti.W1p.value h y) ^ 2)) : EReal)
  else
    ⊤

/-- Unfolding identity for `rescaledFoundationEnergy`. -/
theorem rescaledFoundationEnergy_def (W : ℝ → ℝ) (eps mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) :
    rescaledFoundationEnergy W eps mu lam hlam h = by
      classical
      exact if hex : 0 < eps ∧ ∃ w : H2Interval lam,
          TauCeti.Wkp.firstOrder 1 w = h ∧
          (∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 < TauCeti.W1p.gradient h y) ∧
          TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
          TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1 then
        ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
          ((eps / 2) * (TauCeti.Wkp.iteratedGradient 1 hex.2.choose y 1) ^ 2 +
            (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.gradient h y) +
            (mu * TauCeti.W1p.gradient h y / 2) *
              (y - lam * TauCeti.W1p.value h y) ^ 2)) : EReal)
      else
        ⊤ := rfl

/-- Evaluation of `rescaledFoundationEnergy` on a given `w : H2Interval lam` with
`firstOrder 1 w = h`. -/
theorem rescaledFoundationEnergy_eq_of_w2p (W : ℝ → ℝ) {eps mu lam : ℝ} (hlam : 0 < lam)
    (heps : 0 < eps) (w : H2Interval lam) (h : H1Interval lam)
    (hwh : TauCeti.Wkp.firstOrder 1 w = h)
    (hpos : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 < TauCeti.W1p.gradient h y)
    (hbc0 : TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0)
    (hbc1 : TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1) :
    rescaledFoundationEnergy W eps mu lam hlam h =
      ((∫⁻ y in Ioo 0 lam, ENNReal.ofReal
        ((eps / 2) * (TauCeti.Wkp.iteratedGradient 1 w y 1) ^ 2 +
          (1 / eps) * inverseStoredEnergy W (TauCeti.W1p.gradient h y) +
          (mu * TauCeti.W1p.gradient h y / 2) *
            (y - lam * TauCeti.W1p.value h y) ^ 2)) : EReal) := by
  classical
  have hex : 0 < eps ∧ ∃ w' : H2Interval lam,
      TauCeti.Wkp.firstOrder 1 w' = h ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam), 0 < TauCeti.W1p.gradient h y) ∧
      TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1 :=
    ⟨heps, w, hwh, hpos, hbc0, hbc1⟩
  unfold rescaledFoundationEnergy
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hw_eq : hex.2.choose = w :=
    TauCeti.Wkp.ext 2 (by
      rw [← TauCeti.Wkp.value_firstOrder, ← TauCeti.Wkp.value_firstOrder,
        hex.2.choose_spec.1, hwh])
  rw [hw_eq]

/-- Sharp-interface limit functional `V[h]` (`\label{eq11}`) on `H¹(0, λ)`. -/
def sharpFoundationEnergy (W : ℝ → ℝ) (mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) : EReal := by
  classical
  exact if IsPiecewiseAffineOnInterval lam h ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 lam),
        TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1) ∧
      TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
      TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1 then
    ((surfaceEnergyConst W * (jumpCount lam (TauCeti.W1p.gradient h) : ℝ) +
      (mu / 2) * ∫ y in (0 : ℝ)..lam,
        TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 : ℝ) : EReal)
  else
    ⊤

/-- Unfolding identity for `sharpFoundationEnergy`. -/
theorem sharpFoundationEnergy_def (W : ℝ → ℝ) (mu lam : ℝ) (hlam : 0 < lam)
    (h : H1Interval lam) :
    sharpFoundationEnergy W mu lam hlam h = by
      classical
      exact if IsPiecewiseAffineOnInterval lam h ∧
          (∀ᵐ y ∂volume.restrict (Ioo 0 lam),
            TauCeti.W1p.gradient h y = 0 ∨ TauCeti.W1p.gradient h y = 1) ∧
          TauCeti.W1p.intervalRepresentativeL hlam h ⟨0, ⟨le_rfl, hlam.le⟩⟩ = 0 ∧
          TauCeti.W1p.intervalRepresentativeL hlam h ⟨lam, ⟨hlam.le, le_rfl⟩⟩ = 1 then
        ((surfaceEnergyConst W * (jumpCount lam (TauCeti.W1p.gradient h) : ℝ) +
          (mu / 2) * ∫ y in (0 : ℝ)..lam,
            TauCeti.W1p.gradient h y * (y - lam * TauCeti.W1p.value h y) ^ 2 : ℝ) : EReal)
      else
        ⊤ := rfl

end Papers.arxiv_2403_00838
