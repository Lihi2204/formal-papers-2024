module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Felipe Serrano, Timo Berthold,
   Ambros Gleixner, Jakob Nordström, "Cut-based Conflict Analysis in Mixed Integer
   Programming", arXiv:2410.15110 (v2), https://arxiv.org/abs/2410.15110. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_15110.CuttingPlanes
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous-Variable Resolution and Reason Reduction for Mixed Binary Programs

This module formalizes the analytical foundations of cut-based conflict analysis for mixed binary
programs (Section 6, `chapters/mixedbinary.tex` of `arXiv:2410.15110v2`):

- Automatic tight propagation of continuous variables (`propagatesTightlyStep_of_notMem`) and local
  infeasibility preservation under continuous-variable resolution (`continuous_var_resolution`).
- Proposition 4 (`\label{prop:remove-continuous-var-from-reason2}`): eliminating a non-relaxable
  continuous variable from a reason constraint by resolving against its continuous reason constraint
  always produces an at-least-as-strong bound on `x_r`, formalized both set-wise
  (`remove_continuous_var_from_reason`) and in explicit `propBound` / `deducedLower` /
  `deducedUpper` forms (`propBound_le_resolve_of_pos`, `resolve_le_propBound_of_neg`, plus direct
  `PropagatesStep` corollaries).
- Remark 3 (`\label{rem:continuous-reduction}`): when resolving out a continuous variable reverses
  or zeroes the sign of `x_r`'s coefficient in `C_reason`, the resolvent is already locally
  infeasible (`rem_continuous_reduction_infeasible`).

## Main declarations

- `Papers.«arxiv-2410.15110».propagatesTightlyStep_of_notMem`,
  `Papers.«arxiv-2410.15110».continuous_var_resolution`.
- `Papers.«arxiv-2410.15110».remove_continuous_var_from_reason`,
  `Papers.«arxiv-2410.15110».propBound_le_resolve_of_pos`,
  `Papers.«arxiv-2410.15110».resolve_le_propBound_of_neg`,
  `Papers.«arxiv-2410.15110».propBound_le_resolve_of_propagatesStep_pos`,
  `Papers.«arxiv-2410.15110».resolve_le_propBound_of_propagatesStep_neg`.
- `Papers.«arxiv-2410.15110».rem_continuous_reduction_infeasible`.

## Source correspondence

Compiled source in `chapters/mixedbinary.tex`
(`arXiv:2410.15110v2`):

- Continuous tight propagation & resolution (lines 10–12): `propagatesTightlyStep_of_notMem`,
  `continuous_var_resolution`.
- `\label{prop:remove-continuous-var-from-reason2}` (lines 59–104):
  `remove_continuous_var_from_reason`, `propBound_le_resolve_of_pos`, `resolve_le_propBound_of_neg`,
  `propBound_le_resolve_of_propagatesStep_pos`, `resolve_le_propBound_of_propagatesStep_neg`.
- `\label{rem:continuous-reduction}` (lines 106–129): `rem_continuous_reduction_infeasible`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_15110

open scoped Matrix
open BoxProjection Optimization

private lemma ereal_coe_finset_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, ((f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma sum_ereal_ne_bot {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a t)
    have hft := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    generalize f a = x at hfa ⊢; generalize (∑ i ∈ t, f i) = y at hft ⊢
    induction x using EReal.rec with
    | bot => exact False.elim (hfa rfl)
    | coe _ =>
      induction y using EReal.rec with
      | bot => exact False.elim (hft rfl)
      | coe _ => rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top => rw [EReal.coe_add_top]; exact top_ne_bot
    | top => rw [EReal.top_add_of_ne_bot hft]; exact top_ne_bot

private lemma term_ne_top_of_sum_ne_top {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hsum : ∑ i ∈ s, f i ≠ ⊤) {j : α} (hj : j ∈ s) : f j ≠ ⊤ := by
  classical
  intro htop; refine hsum ?_; rw [← Finset.add_sum_erase s f hj, htop]
  exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun k hk ↦ hnb k (Finset.mem_of_mem_erase hk))

private lemma sum_ereal_toReal_eq {α : Type*} {s : Finset α} {f : α → EReal}
    (hnb : ∀ i ∈ s, f i ≠ ⊥) (hnt : ∑ i ∈ s, f i ≠ ⊤) :
    (∑ i ∈ s, f i).toReal = ∑ i ∈ s, (f i).toReal := by
  have hE : ∑ i ∈ s, f i = ((∑ i ∈ s, (f i).toReal : ℝ) : EReal) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun j hj ↦
      (EReal.coe_toReal (term_ne_top_of_sum_ne_top hnb hnt hj) (hnb j hj)).symm
  rw [hE, EReal.toReal_coe]

private lemma resMaxAct_ne_bot {n : Type*} [Fintype n] (C : LinearConstraint n)
    {ρ : NodeState n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (r : n) : resMaxAct C ρ r ≠ ⊥ := by
  rw [resMaxAct_def]; refine sum_ereal_ne_bot _ fun j _ ↦ ?_
  rcases isExtendedBox_iff.mp hbox j with ⟨hlu, hl, hu⟩; exact termMaxAct_ne_bot (C.a j) hlu hl hu

private lemma sum_erase_mul_le_resMaxAct_toReal {n : Type*} [Fintype n] [DecidableEq n]
    {C : LinearConstraint n} {ρ : NodeState n} {r : n}
    (hbox : IsExtendedBox ρ.ℓ ρ.u) (hres : resMaxAct C ρ r < ⊤) {x : n → ℝ} (hx : x ∈ ρ.localBox) :
    ∑ j ∈ Finset.univ.erase r, C.a j * x j ≤ (resMaxAct C ρ r).toReal := by
  have hcoe := (EReal.coe_toReal (ne_of_lt hres) (resMaxAct_ne_bot C hbox r)).symm
  have hle : ((∑ j ∈ Finset.univ.erase r, C.a j * x j : ℝ) : EReal) ≤ resMaxAct C ρ r := by
    rw [ereal_coe_finset_sum, resMaxAct_eq_sum_erase]
    exact Finset.sum_le_sum fun j _ ↦ coe_mul_le_termMaxAct (C.a j)
      (mem_extendedScalarInterval_iff.mpr ((NodeState.mem_localBox_iff.mp hx) j))
  exact EReal.coe_le_coe_iff.mp (hcoe ▸ hle)

private lemma termMaxAct_le_of_forall_mem {b M : ℝ} {l u : EReal}
    (hlu : l ≤ u) (hl : l ≠ ⊤) (hu : u ≠ ⊥)
    (h : ∀ x ∈ extendedScalarInterval l u, b * x ≤ M) : termMaxAct b l u ≤ (M : EReal) := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [termMaxAct_of_neg hb hlu]
    have hlb : l ≠ ⊥ := fun hlbot ↦ by
      subst hlbot; let u0 : ℝ := if u = ⊤ then 0 else u.toReal; let x : ℝ := min u0 ((M + 1) / b)
      have hxu : (x : EReal) ≤ u := by
        by_cases hut : u = ⊤; · simp [hut]
        · rw [← EReal.coe_toReal hut hu, EReal.coe_le_coe_iff]
          exact le_trans (min_le_left _ _) (by simp [u0, hut])
      have h1 := mul_le_mul_of_nonpos_left (min_le_right u0 ((M + 1) / b)) (le_of_lt hb)
      rw [mul_div_cancel₀ _ (ne_of_lt hb)] at h1
      linarith [h x (mem_extendedScalarInterval_iff.mpr ⟨bot_le, hxu⟩)]
    lift l to ℝ using ⟨hl, hlb⟩ with lr; rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact h lr (mem_extendedScalarInterval_iff.mpr ⟨le_rfl, hlu⟩)
  · rw [termMaxAct_zero]
    rcases nonempty_extendedScalarInterval_iff.mpr ⟨hlu, hl, hu⟩ with ⟨x₀, hx₀⟩
    exact_mod_cast (by simpa using h x₀ hx₀ : 0 ≤ M)
  · rw [termMaxAct_of_pos hb hlu]
    have hut : u ≠ ⊤ := fun hutop ↦ by
      subst hutop; let l0 : ℝ := if l = ⊥ then 0 else l.toReal; let x : ℝ := max l0 ((M + 1) / b)
      have hlx : l ≤ (x : EReal) := by
        by_cases hlb : l = ⊥; · simp [hlb]
        · rw [← EReal.coe_toReal hl hlb, EReal.coe_le_coe_iff]
          exact le_trans (by simp [l0, hlb]) (le_max_left _ _)
      have h1 := mul_le_mul_of_nonneg_left (le_max_right l0 ((M + 1) / b)) (le_of_lt hb)
      rw [mul_div_cancel₀ _ (ne_of_gt hb)] at h1
      linarith [h x (mem_extendedScalarInterval_iff.mpr ⟨hlx, le_top⟩)]
    lift u to ℝ using ⟨hut, hu⟩ with ur; rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
    exact h ur (mem_extendedScalarInterval_iff.mpr ⟨hlu, le_rfl⟩)

private lemma tightens_of_propagatesStep {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {r : n}
    (hstep : PropagatesStep I C ρPre ρPost r) : ρPre.Tightens ρPost := by
  rcases propagatesStep_iff.mp hstep with ⟨_, _, _, _, hother, hdir⟩
  refine NodeState.tightens_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · by_cases hj : j = r
    · subst hj; rcases hdir with ⟨_, hlt, heq, _⟩ | ⟨_, _, _, heq⟩
      · exact le_of_lt (heq ▸ hlt)
      · exact le_of_eq heq.symm
    · exact le_of_eq (hother j hj).1.symm
  · by_cases hj : j = r
    · subst hj; rcases hdir with ⟨_, _, _, heq⟩ | ⟨_, hlt, heq, _⟩
      · exact le_of_eq heq
      · exact le_of_lt (heq ▸ hlt)
    · exact le_of_eq (hother j hj).2

private lemma tightens_trans {n : Type*} {ρ₁ ρ₂ ρ₃ : NodeState n}
    (h₁₂ : ρ₁.Tightens ρ₂) (h₂₃ : ρ₂.Tightens ρ₃) : ρ₁.Tightens ρ₃ :=
  NodeState.tightens_iff.mpr
    ⟨fun j ↦ le_trans (NodeState.tightens_iff.mp h₁₂ |>.1 j) (NodeState.tightens_iff.mp h₂₃ |>.1 j),
     fun j ↦ le_trans (NodeState.tightens_iff.mp h₂₃ |>.2 j) (NodeState.tightens_iff.mp h₁₂ |>.2 j)⟩

/-! ### Continuous-variable propagation tightness and resolution (`mixedbinary.tex:10-12`) -/

/-- Continuous variables (`c ∉ I`) are always propagated tightly (`mixedbinary.tex:10`). -/
theorem propagatesTightlyStep_of_notMem {n : Type*} [Fintype n] {I : Set n}
    {C : LinearConstraint n} {ρPre ρPost : NodeState n} {c : n}
    (hc : c ∉ I) (hstep : PropagatesStep I C ρPre ρPost c) :
    PropagatesTightlyStep I C ρPre ρPost c :=
  propagatesTightlyStep_iff.mpr ⟨hstep, isTightProp_iff.mpr (Or.inl hc)⟩

/-- Resolving a continuous variable (`mixedbinary.tex:10-12`): if `c ∉ I`, `C_cont` propagates `c`
from `ρPre` to `ρPost`, and `C_confl` is feasible in `ρPre` but infeasible in `ρPost`, then
`resolve C_cont C_confl c` is infeasible in `ρPre`. -/
theorem continuous_var_resolution {n : Type*} [Fintype n] {I : Set n}
    {C_cont C_confl : LinearConstraint n} {ρPre ρPost : NodeState n} {c : n}
    (hc : c ∉ I) (hstep : PropagatesStep I C_cont ρPre ρPost c)
    (hfeas : IsFeasible C_confl ρPre) (hinf : IsInfeasible C_confl ρPost) :
    IsInfeasible (resolve C_cont C_confl c) ρPre := by
  classical
  rcases propagatesStep_iff.mp hstep with ⟨hboxPre, hboxPost, _, hresCont, hother, hdir⟩
  have hres_eq : resMaxAct C_confl ρPost c = resMaxAct C_confl ρPre c := by
    rw [resMaxAct_eq_sum_erase, resMaxAct_eq_sum_erase]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rcases hother j (Finset.ne_of_mem_erase hj) with ⟨hℓj, huj⟩; rw [hℓj, huj]
  have hlt_act : maxAct C_confl ρPost < maxAct C_confl ρPre :=
    lt_of_lt_of_le (isInfeasible_iff.mp hinf) (isFeasible_iff.mp hfeas)
  have hluPre := (isExtendedBox_iff.mp hboxPre c).1
  have hluPost := (isExtendedBox_iff.mp hboxPost c).1
  have hresConfl_lt : resMaxAct C_confl ρPre c < ⊤ := by
    rw [← hres_eq]; by_contra hge
    rcases isExtendedBox_iff.mp hboxPost c with ⟨hlu, hl, hu⟩
    have hmax_top : maxAct C_confl ρPost = ⊤ := by
      rw [maxAct_eq_term_add_resMaxAct C_confl ρPost c, top_le_iff.mp (not_lt.mp hge),
        EReal.add_top_of_ne_bot (termMaxAct_ne_bot _ hlu hl hu)]
    exact not_top_lt (hmax_top ▸ isInfeasible_iff.mp hinf)
  let R_cont := (resMaxAct C_cont ρPre c).toReal
  let R_confl := (resMaxAct C_confl ρPre c).toReal
  have hR_confl : resMaxAct C_confl ρPost c = (R_confl : EReal) :=
    hres_eq.trans
      (EReal.coe_toReal (ne_of_lt hresConfl_lt) (resMaxAct_ne_bot C_confl hboxPre c)).symm
  have hsign_lt : C_cont.a c * C_confl.a c < 0 ∧
      C_confl.a c * propBound C_cont ρPre c + R_confl < C_confl.rhs := by
    rcases hdir with ⟨haCont, _, hℓPost, huPost⟩ | ⟨haCont, _, huPost, hℓPost⟩
    · rw [deducedLower_of_notMem _ _ hc] at hℓPost
      have haConfl : C_confl.a c < 0 := by
        by_contra hnn
        have hteq : termMaxAct (C_confl.a c) (ρPost.ℓ c) (ρPost.u c) =
            termMaxAct (C_confl.a c) (ρPre.ℓ c) (ρPre.u c) := by
          rcases eq_or_lt_of_le (not_lt.mp hnn) with h0 | hpos
          · simp [← h0]
          · rw [termMaxAct_of_pos hpos hluPost, termMaxAct_of_pos hpos hluPre, huPost]
        rw [maxAct_eq_term_add_resMaxAct C_confl ρPost c,
          maxAct_eq_term_add_resMaxAct C_confl ρPre c, hteq, hres_eq] at hlt_act
        exact lt_irrefl _ hlt_act
      have hmaxPost : maxAct C_confl ρPost =
          ((C_confl.a c * propBound C_cont ρPre c + R_confl : ℝ) : EReal) := by
        rw [maxAct_eq_term_add_resMaxAct C_confl ρPost c, termMaxAct_of_neg haConfl hluPost,
          hℓPost, hR_confl, ← EReal.coe_mul, ← EReal.coe_add]
      exact ⟨mul_neg_of_pos_of_neg haCont haConfl,
        EReal.coe_lt_coe_iff.mp (hmaxPost ▸ isInfeasible_iff.mp hinf)⟩
    · rw [deducedUpper_of_notMem _ _ hc] at huPost
      have haConfl : 0 < C_confl.a c := by
        by_contra hnp
        have hteq : termMaxAct (C_confl.a c) (ρPost.ℓ c) (ρPost.u c) =
            termMaxAct (C_confl.a c) (ρPre.ℓ c) (ρPre.u c) := by
          rcases eq_or_lt_of_le (not_lt.mp hnp) with h0 | hneg
          · simp [h0]
          · rw [termMaxAct_of_neg hneg hluPost, termMaxAct_of_neg hneg hluPre, hℓPost]
        rw [maxAct_eq_term_add_resMaxAct C_confl ρPost c,
          maxAct_eq_term_add_resMaxAct C_confl ρPre c, hteq, hres_eq] at hlt_act
        exact lt_irrefl _ hlt_act
      have hmaxPost : maxAct C_confl ρPost =
          ((C_confl.a c * propBound C_cont ρPre c + R_confl : ℝ) : EReal) := by
        rw [maxAct_eq_term_add_resMaxAct C_confl ρPost c, termMaxAct_of_pos haConfl hluPost,
          huPost, hR_confl, ← EReal.coe_mul, ← EReal.coe_add]
      exact ⟨mul_neg_of_neg_of_pos haCont haConfl,
        EReal.coe_lt_coe_iff.mp (hmaxPost ▸ isInfeasible_iff.mp hinf)⟩
  rcases hsign_lt with ⟨hprod, hltR⟩
  have hstrict : |C_confl.a c| * R_cont + |C_cont.a c| * R_confl <
      (resolve C_cont C_confl c).rhs := by
    rw [resolve_rhs]; rw [propBound_def] at hltR
    have hac_ne : C_cont.a c ≠ 0 := fun h0 ↦ by simp [h0] at hprod
    have hmul := mul_lt_mul_of_pos_left hltR (abs_pos.mpr hac_ne)
    have hdiv : |C_cont.a c| * C_confl.a c / C_cont.a c = -|C_confl.a c| := by
      rcases lt_or_gt_of_ne hac_ne with hac | hac
      · have hpos : 0 < C_confl.a c := by nlinarith
        rw [abs_of_neg hac, abs_of_pos hpos, neg_mul, neg_div, mul_div_cancel_left₀ _ hac_ne]
      · have hneg : C_confl.a c < 0 := by nlinarith
        rw [abs_of_pos hac, abs_of_neg hneg, mul_div_cancel_left₀ _ hac_ne, neg_neg]
    have hsimp : |C_cont.a c| * (C_confl.a c * ((C_cont.rhs - R_cont) / C_cont.a c) + R_confl) =
        -|C_confl.a c| * (C_cont.rhs - R_cont) + |C_cont.a c| * R_confl := by
      calc |C_cont.a c| * (C_confl.a c * ((C_cont.rhs - R_cont) / C_cont.a c) + R_confl)
          = (|C_cont.a c| * C_confl.a c / C_cont.a c) * (C_cont.rhs - R_cont) +
              |C_cont.a c| * R_confl := by ring
        _ = -|C_confl.a c| * (C_cont.rhs - R_cont) + |C_cont.a c| * R_confl := by rw [hdiv]
    linarith
  rw [isInfeasible_iff_forall_not_satisfies hboxPre]; intro x hx hsat
  have hdot : (resolve C_cont C_confl c).a ⬝ᵥ x =
      |C_confl.a c| * (∑ j ∈ Finset.univ.erase c, C_cont.a j * x j) +
        |C_cont.a c| * (∑ j ∈ Finset.univ.erase c, C_confl.a j * x j) := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c),
      resolve_a_self_of_mul_nonpos (le_of_lt hprod), zero_mul, zero_add]
    simp only [resolve_a, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hle : (resolve C_cont C_confl c).a ⬝ᵥ x ≤
      |C_confl.a c| * R_cont + |C_cont.a c| * R_confl := by
    rw [hdot]; exact add_le_add
      (mul_le_mul_of_nonneg_left (sum_erase_mul_le_resMaxAct_toReal hboxPre hresCont hx)
        (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (sum_erase_mul_le_resMaxAct_toReal hboxPre hresConfl_lt hx)
        (abs_nonneg _))
  linarith [LinearConstraint.satisfies_iff.mp hsat]

/-! ### Proposition 4 and Remark 3 (`mixedbinary.tex:59-129`) -/

private theorem resolve_cont_residual_ineq {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤) :
    0 < |C_cont.a c| ∧ 0 < |C_reason.a c| ∧
    termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r) < ⊤ ∧
    resMaxAct (resolve C_reason C_cont c) ρ₂Pre r < ⊤ ∧
    |C_cont.a c| * (C_reason.rhs - (resMaxAct C_reason ρ₂Pre r).toReal) +
      |C_reason.a c| * (termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r)).toReal ≤
        (resolve C_reason C_cont c).rhs -
          (resMaxAct (resolve C_reason C_cont c) ρ₂Pre r).toReal := by
  classical
  rcases propagatesStep_iff.mp hpropCont with ⟨hbox₁, _, _, hres₁, _, hdir₁⟩
  have ht₁₂ := tightens_trans (tightens_of_propagatesStep hpropCont) htight
  have hac_ne : C_reason.a c ≠ 0 := fun h0 ↦
    (isNonRelaxable_iff.mp hnr) (isRelaxable_iff.mpr (Or.inl h0))
  let α := |C_cont.a c|; let β := |C_reason.a c|; have hβ_pos : 0 < β := abs_pos.mpr hac_ne
  let J := (Finset.univ.erase r).erase c
  have hJ_swap : (Finset.univ.erase c).erase r = J := by ext j; simp [J]; tauto
  have hnb₁ : ∀ j, termMaxAct (C_cont.a j) (ρ₁Pre.ℓ j) (ρ₁Pre.u j) ≠ ⊥ := fun j ↦ by
    rcases isExtendedBox_iff.mp hbox₁ j with ⟨hlu, hl, hu⟩; exact termMaxAct_ne_bot _ hlu hl hu
  have hnb₂ : ∀ j, termMaxAct (C_reason.a j) (ρ₂Pre.ℓ j) (ρ₂Pre.u j) ≠ ⊥ := fun j ↦ by
    rcases isExtendedBox_iff.mp hbox₂ j with ⟨hlu, hl, hu⟩; exact termMaxAct_ne_bot _ hlu hl hu
  let S₁ : EReal := ∑ j ∈ J, termMaxAct (C_cont.a j) (ρ₁Pre.ℓ j) (ρ₁Pre.u j)
  let S₂ : EReal := ∑ j ∈ J, termMaxAct (C_reason.a j) (ρ₂Pre.ℓ j) (ρ₂Pre.u j)
  have hres₁_split : resMaxAct C_cont ρ₁Pre c =
      termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r) + S₁ := by
    rw [resMaxAct_eq_sum_erase, ← Finset.add_sum_erase (Finset.univ.erase c) _
      (Finset.mem_erase.mpr ⟨hcr.symm, Finset.mem_univ r⟩), hJ_swap]
  have hres₂_split : resMaxAct C_reason ρ₂Pre r =
      termMaxAct (C_reason.a c) (ρ₂Pre.ℓ c) (ρ₂Pre.u c) + S₂ := by
    rw [resMaxAct_eq_sum_erase, ← Finset.add_sum_erase (Finset.univ.erase r) _
      (Finset.mem_erase.mpr ⟨hcr, Finset.mem_univ c⟩)]
  have hS₁_nb : S₁ ≠ ⊥ := sum_ereal_ne_bot J fun j _ ↦ hnb₁ j
  have hS₂_nb : S₂ ≠ ⊥ := sum_ereal_ne_bot J fun j _ ↦ hnb₂ j
  have htr₁_nt : termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r) ≠ ⊤ := fun ht ↦
    ne_of_lt hres₁ (by rw [hres₁_split, ht, EReal.top_add_of_ne_bot hS₁_nb])
  have hS₁_nt : S₁ ≠ ⊤ := fun ht ↦
    ne_of_lt hres₁ (by rw [hres₁_split, ht, EReal.add_top_of_ne_bot (hnb₁ r)])
  have hS₂_nt : S₂ ≠ ⊤ := fun ht ↦
    ne_of_lt hres₂ (by rw [hres₂_split, ht, EReal.add_top_of_ne_bot (hnb₂ c)])
  have hR₁_eq : (resMaxAct C_cont ρ₁Pre c).toReal =
      (termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r)).toReal + S₁.toReal := by
    have hE : resMaxAct C_cont ρ₁Pre c =
        (((termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r)).toReal + S₁.toReal : ℝ) : EReal) := by
      rw [hres₁_split, EReal.coe_add, EReal.coe_toReal htr₁_nt (hnb₁ r),
        EReal.coe_toReal hS₁_nt hS₁_nb]
    rw [hE, EReal.toReal_coe]
  have htc₂_formula : 0 < α ∧ C_reason.a c * C_cont.a c ≤ 0 ∧
      termMaxAct (C_reason.a c) (ρ₂Pre.ℓ c) (ρ₂Pre.u c) =
        ((-β * ((C_cont.rhs - (resMaxAct C_cont ρ₁Pre c).toReal) / α) : ℝ) : EReal) := by
    have hlu₂c := (isExtendedBox_iff.mp hbox₂ c).1
    rcases lt_trichotomy (C_reason.a c) 0 with hrc | h0 | hrc
    · rcases hactive.1 hrc with ⟨hℓeq, hac_pos⟩
      rcases hdir₁ with ⟨_, _, hℓ₁, _⟩ | ⟨hac_neg, _, _, _⟩
      · rw [deducedLower_of_notMem _ _ hcI] at hℓ₁
        refine ⟨abs_pos.mpr (ne_of_gt hac_pos), le_of_lt (mul_neg_of_neg_of_pos hrc hac_pos), ?_⟩
        rw [termMaxAct_of_neg hrc hlu₂c, hℓeq, hℓ₁, ← EReal.coe_mul, propBound_def]
        congr 1; simp [α, β, abs_of_pos hac_pos, abs_of_neg hrc]
      · linarith
    · exact False.elim (hac_ne h0)
    · rcases hactive.2 hrc with ⟨hueq, hac_neg⟩
      rcases hdir₁ with ⟨hac_pos, _, _, _⟩ | ⟨_, _, hu₁, _⟩
      · linarith
      · rw [deducedUpper_of_notMem _ _ hcI] at hu₁
        refine ⟨abs_pos.mpr (ne_of_lt hac_neg), le_of_lt (mul_neg_of_pos_of_neg hrc hac_neg), ?_⟩
        rw [termMaxAct_of_pos hrc hlu₂c, hueq, hu₁, ← EReal.coe_mul, propBound_def]
        congr 1; simp only [α, β, abs_of_neg hac_neg, abs_of_pos hrc]; ring
  rcases htc₂_formula with ⟨hα_pos, hopp, htc₂⟩
  have hR₂_eq : (resMaxAct C_reason ρ₂Pre r).toReal =
      -β * ((C_cont.rhs - (resMaxAct C_cont ρ₁Pre c).toReal) / α) + S₂.toReal := by
    have hE : resMaxAct C_reason ρ₂Pre r =
        (((-β * ((C_cont.rhs - (resMaxAct C_cont ρ₁Pre c).toReal) / α) +
          S₂.toReal : ℝ)) : EReal) := by
      rw [hres₂_split, htc₂, EReal.coe_add, EReal.coe_toReal hS₂_nt hS₂_nb]
    rw [hE, EReal.toReal_coe]
  let C_agg := resolve C_reason C_cont c
  have hJ_term : ∀ j ∈ J, termMaxAct (C_agg.a j) (ρ₂Pre.ℓ j) (ρ₂Pre.u j) ≤
      ((α * (termMaxAct (C_reason.a j) (ρ₂Pre.ℓ j) (ρ₂Pre.u j)).toReal +
        β * (termMaxAct (C_cont.a j) (ρ₁Pre.ℓ j) (ρ₁Pre.u j)).toReal : ℝ) : EReal) := by
    intro j hj; rcases isExtendedBox_iff.mp hbox₂ j with ⟨hlu₂, hl₂, hu₂⟩
    have htj₂_nt := term_ne_top_of_sum_ne_top (fun k _ ↦ hnb₂ k) hS₂_nt hj
    have htj₁_nt := term_ne_top_of_sum_ne_top (fun k _ ↦ hnb₁ k) hS₁_nt hj
    refine termMaxAct_le_of_forall_mem hlu₂ hl₂ hu₂ fun v hv ↦ ?_
    have hv₁ : v ∈ extendedScalarInterval (ρ₁Pre.ℓ j) (ρ₁Pre.u j) :=
      mem_extendedScalarInterval_iff.mpr
        ⟨le_trans (NodeState.tightens_iff.mp ht₁₂ |>.1 j) (mem_extendedScalarInterval_iff.mp hv).1,
         le_trans (mem_extendedScalarInterval_iff.mp hv).2 (NodeState.tightens_iff.mp ht₁₂ |>.2 j)⟩
    have hv_reason := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal htj₂_nt (hnb₂ j)).symm ▸
      coe_mul_le_termMaxAct (C_reason.a j) hv)
    have hv_cont := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal htj₁_nt (hnb₁ j)).symm ▸
      coe_mul_le_termMaxAct (C_cont.a j) hv₁)
    rw [resolve_a]; nlinarith
  have hres_agg_le : resMaxAct C_agg ρ₂Pre r ≤ ((α * S₂.toReal + β * S₁.toReal : ℝ) : EReal) := by
    rw [resMaxAct_eq_sum_erase, ← Finset.add_sum_erase (Finset.univ.erase r) _
      (Finset.mem_erase.mpr ⟨hcr, Finset.mem_univ c⟩),
      show C_agg.a c = 0 from resolve_a_self_of_mul_nonpos hopp, termMaxAct_zero, zero_add]
    refine le_trans (ereal_coe_finset_sum J _ ▸ Finset.sum_le_sum hJ_term) ?_
    rw [EReal.coe_le_coe_iff, sum_ereal_toReal_eq (fun k _ ↦ hnb₂ k) hS₂_nt,
      sum_ereal_toReal_eq (fun k _ ↦ hnb₁ k) hS₁_nt, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
  have hres_agg_lt : resMaxAct C_agg ρ₂Pre r < ⊤ := lt_of_le_of_lt hres_agg_le (EReal.coe_lt_top _)
  have hR_agg_le : (resMaxAct C_agg ρ₂Pre r).toReal ≤ α * S₂.toReal + β * S₁.toReal :=
    EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (ne_of_lt hres_agg_lt)
      (resMaxAct_ne_bot C_agg hbox₂ r)).symm ▸ hres_agg_le)
  refine ⟨hα_pos, hβ_pos, lt_top_iff_ne_top.mpr htr₁_nt, hres_agg_lt, ?_⟩
  rw [hR₂_eq, hR₁_eq, resolve_rhs]
  have hident : α * (C_reason.rhs -
        (-β * ((C_cont.rhs - ((termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r)).toReal +
          S₁.toReal)) / α) + S₂.toReal)) +
      β * (termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r)).toReal =
      α * C_reason.rhs + β * C_cont.rhs - (α * S₂.toReal + β * S₁.toReal) := by
    field_simp [ne_of_gt hα_pos]; ring
  linarith

/-- Proposition 4 (`\label{prop:remove-continuous-var-from-reason2}`, `mixedbinary.tex:59-104`),
set-wise bound dominance: for every `x ∈ ρ₂Pre.localBox`, if `x` satisfies the `x_r`-bound implied
by `resolve C_reason C_cont c` in `ρ₂Pre`, then `x r` satisfies the `x_r`-bound implied by
`C_reason` in `ρ₂Pre`. -/
theorem remove_continuous_var_from_reason {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤) :
    resMaxAct (resolve C_reason C_cont c) ρ₂Pre r < ⊤ ∧
    ∀ x ∈ ρ₂Pre.localBox,
      (resolve C_reason C_cont c).rhs -
          (resMaxAct (resolve C_reason C_cont c) ρ₂Pre r).toReal ≤
        (resolve C_reason C_cont c).a r * x r →
      C_reason.rhs - (resMaxAct C_reason ρ₂Pre r).toReal ≤ C_reason.a r * x r := by
  rcases resolve_cont_residual_ineq hcI hcr hpropCont htight hbox₂ hnr hactive hres₂ with
    ⟨hα_pos, hβ_pos, htr₁, hres_agg, hineq⟩
  refine ⟨hres_agg, fun x hx hagg ↦ ?_⟩
  have ht₁₂ := tightens_trans (tightens_of_propagatesStep hpropCont) htight
  have hxr₁ : x r ∈ extendedScalarInterval (ρ₁Pre.ℓ r) (ρ₁Pre.u r) :=
    mem_extendedScalarInterval_iff.mpr
      ⟨le_trans (NodeState.tightens_iff.mp ht₁₂ |>.1 r) ((NodeState.mem_localBox_iff.mp hx) r).1,
       le_trans ((NodeState.mem_localBox_iff.mp hx) r).2 (NodeState.tightens_iff.mp ht₁₂ |>.2 r)⟩
  rcases isExtendedBox_iff.mp (propagatesStep_iff.mp hpropCont).1 r with ⟨hlu, hl, hu⟩
  have hxr_le : C_cont.a r * x r ≤ (termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r)).toReal :=
    EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (ne_of_lt htr₁)
      (termMaxAct_ne_bot _ hlu hl hu)).symm ▸ coe_mul_le_termMaxAct (C_cont.a r) hxr₁)
  rw [resolve_a] at hagg
  exact le_of_mul_le_mul_left
    (by nlinarith [mul_le_mul_of_nonneg_left hxr_le (le_of_lt hβ_pos)] :
      |C_cont.a c| * (C_reason.rhs - (resMaxAct C_reason ρ₂Pre r).toReal) ≤
        |C_cont.a c| * (C_reason.a r * x r)) hα_pos

private lemma resolve_a_mul_propBound_le {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤) (har_ne : C_reason.a r ≠ 0)
    (hp_mem : propBound C_reason ρ₂Pre r ∈ extendedScalarInterval (ρ₂Pre.ℓ r) (ρ₂Pre.u r)) :
    (resolve C_reason C_cont c).a r * propBound C_reason ρ₂Pre r ≤
      (resolve C_reason C_cont c).rhs -
        (resMaxAct (resolve C_reason C_cont c) ρ₂Pre r).toReal := by
  rcases resolve_cont_residual_ineq hcI hcr hpropCont htight hbox₂ hnr hactive hres₂ with
    ⟨_, hβ_pos, htr₁, _, hineq⟩
  have ht₁₂ := tightens_trans (tightens_of_propagatesStep hpropCont) htight
  rcases mem_extendedScalarInterval_iff.mp hp_mem with ⟨hlp, hpu⟩
  have hp₁ := mem_extendedScalarInterval_iff.mpr
    ⟨le_trans (NodeState.tightens_iff.mp ht₁₂ |>.1 r) hlp,
     le_trans hpu (NodeState.tightens_iff.mp ht₁₂ |>.2 r)⟩
  rcases isExtendedBox_iff.mp (propagatesStep_iff.mp hpropCont).1 r with ⟨hlu, hl, hu⟩
  have hcont_le := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal (ne_of_lt htr₁)
    (termMaxAct_ne_bot _ hlu hl hu)).symm ▸ coe_mul_le_termMaxAct (C_cont.a r) hp₁)
  have h1 : C_reason.a r * propBound C_reason ρ₂Pre r =
      C_reason.rhs - (resMaxAct C_reason ρ₂Pre r).toReal := by
    rw [propBound_def, mul_div_cancel₀ _ har_ne]
  rw [resolve_a]; nlinarith [mul_le_mul_of_nonneg_left hcont_le (le_of_lt hβ_pos)]

private lemma propBound_mem_interval_of_isFeasible {n : Type*} [Fintype n] {C : LinearConstraint n}
    {ρ : NodeState n} {r : n} (hbox : IsExtendedBox ρ.ℓ ρ.u) (hres : resMaxAct C ρ r < ⊤)
    (hfeas : IsFeasible C ρ) :
    (0 < C.a r → (propBound C ρ r : EReal) ≤ ρ.u r) ∧
    (C.a r < 0 → ρ.ℓ r ≤ (propBound C ρ r : EReal)) := by
  rcases isExtendedBox_iff.mp hbox r with ⟨hlu, hl_nt, hu_nb⟩
  constructor
  · intro hpos; rcases eq_top_or_lt_top (ρ.u r) with hut | hut; · rw [hut]; exact le_top
    lift (ρ.u r) to ℝ using ⟨ne_of_lt hut, hu_nb⟩ with ur hur
    have hmax : maxAct C ρ = ((C.a r * ur + (resMaxAct C ρ r).toReal : ℝ) : EReal) := by
      rw [maxAct_eq_term_add_resMaxAct C ρ r, ← hur, termMaxAct_of_pos hpos hlu, EReal.coe_add,
        EReal.coe_mul, EReal.coe_toReal (ne_of_lt hres) (resMaxAct_ne_bot C hbox r)]
    have hle := EReal.coe_le_coe_iff.mp (hmax ▸ isFeasible_iff.mp hfeas)
    rw [EReal.coe_le_coe_iff, propBound_def, div_le_iff₀ hpos]; linarith
  · intro hneg; rcases eq_bot_or_bot_lt (ρ.ℓ r) with hlb | hlb; · rw [hlb]; exact bot_le
    lift (ρ.ℓ r) to ℝ using ⟨hl_nt, ne_of_gt hlb⟩ with lr hlr
    have hmax : maxAct C ρ = ((C.a r * lr + (resMaxAct C ρ r).toReal : ℝ) : EReal) := by
      rw [maxAct_eq_term_add_resMaxAct C ρ r, ← hlr, termMaxAct_of_neg hneg hlu, EReal.coe_add,
        EReal.coe_mul, EReal.coe_toReal (ne_of_lt hres) (resMaxAct_ne_bot C hbox r)]
    have hle := EReal.coe_le_coe_iff.mp (hmax ▸ isFeasible_iff.mp hfeas)
    rw [EReal.coe_le_coe_iff, propBound_def, le_div_iff_of_neg hneg]; linarith

/-- Proposition 4 (`\label{prop:remove-continuous-var-from-reason2}`), lower-bound propagation form:
when `0 < C_reason.a r`, `IsFeasible C_reason ρ₂Pre`, `ρ₂Pre.ℓ r ≤ propBound C_reason ρ₂Pre r`,
and `0 < (resolve C_reason C_cont c).a r`, eliminating `c` gives the same or a stronger lower
bound (`propBound` and `deducedLower` both increase or stay equal). -/
theorem propBound_le_resolve_of_pos {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤) (hfeas₂ : IsFeasible C_reason ρ₂Pre)
    (ha_reason : 0 < C_reason.a r) (hℓ_le : ρ₂Pre.ℓ r ≤ (propBound C_reason ρ₂Pre r : EReal))
    (ha_agg : 0 < (resolve C_reason C_cont c).a r) :
    propBound C_reason ρ₂Pre r ≤ propBound (resolve C_reason C_cont c) ρ₂Pre r ∧
    deducedLower I C_reason ρ₂Pre r ≤ deducedLower I (resolve C_reason C_cont c) ρ₂Pre r := by
  have hu_ge := (propBound_mem_interval_of_isFeasible hbox₂ hres₂ hfeas₂).1 ha_reason
  have hpb : propBound C_reason ρ₂Pre r ≤ propBound (resolve C_reason C_cont c) ρ₂Pre r := by
    rw [propBound_def (resolve C_reason C_cont c), le_div_iff₀ ha_agg, mul_comm]
    exact resolve_a_mul_propBound_le hcI hcr hpropCont htight hbox₂ hnr hactive hres₂
      (ne_of_gt ha_reason) (mem_extendedScalarInterval_iff.mpr ⟨hℓ_le, hu_ge⟩)
  refine ⟨hpb, ?_⟩
  by_cases hrI : r ∈ I
  · simp only [deducedLower_of_mem _ _ hrI]; exact_mod_cast Int.ceil_mono hpb
  · simp [hrI, hpb]

/-- Symmetric upper-bound form of Proposition 4: when `C_reason.a r < 0`,
`IsFeasible C_reason ρ₂Pre`, `propBound C_reason ρ₂Pre r ≤ ρ₂Pre.u r`, and
`(resolve C_reason C_cont c).a r < 0`, eliminating `c` gives the same or a stronger upper bound. -/
theorem resolve_le_propBound_of_neg {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤) (hfeas₂ : IsFeasible C_reason ρ₂Pre)
    (ha_reason : C_reason.a r < 0) (hu_ge : (propBound C_reason ρ₂Pre r : EReal) ≤ ρ₂Pre.u r)
    (ha_agg : (resolve C_reason C_cont c).a r < 0) :
    propBound (resolve C_reason C_cont c) ρ₂Pre r ≤ propBound C_reason ρ₂Pre r ∧
    deducedUpper I (resolve C_reason C_cont c) ρ₂Pre r ≤ deducedUpper I C_reason ρ₂Pre r := by
  have hℓ_le := (propBound_mem_interval_of_isFeasible hbox₂ hres₂ hfeas₂).2 ha_reason
  have hpb : propBound (resolve C_reason C_cont c) ρ₂Pre r ≤ propBound C_reason ρ₂Pre r := by
    rw [propBound_def (resolve C_reason C_cont c), div_le_iff_of_neg ha_agg, mul_comm]
    exact resolve_a_mul_propBound_le hcI hcr hpropCont htight hbox₂ hnr hactive hres₂
      (ne_of_lt ha_reason) (mem_extendedScalarInterval_iff.mpr ⟨hℓ_le, hu_ge⟩)
  refine ⟨hpb, ?_⟩
  by_cases hrI : r ∈ I
  · simp only [deducedUpper_of_mem _ _ hrI]; exact_mod_cast Int.floor_mono hpb
  · simp [hrI, hpb]

/-- Direct `PropagatesStep` specialization of `propBound_le_resolve_of_pos`: when `C_reason`
propagates `x_r` upward in `ρ₂Pre` (with `ρ₂Pre.ℓ r = ⊥` or integral on `r ∈ I`), eliminating a
non-relaxable continuous variable `c` yields at least as strong a lower bound on `x_r`. -/
theorem propBound_le_resolve_of_propagatesStep_pos {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre ρ₂Post : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hpropReason : PropagatesStep I C_reason ρ₂Pre ρ₂Post r)
    (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (ha_reason : 0 < C_reason.a r)
    (hℓ_int : r ∈ I → ρ₂Pre.ℓ r = ⊥ ∨ ∃ z : ℤ, ρ₂Pre.ℓ r = ((z : ℝ) : EReal))
    (ha_agg : 0 < (resolve C_reason C_cont c).a r) :
    propBound C_reason ρ₂Pre r ≤ propBound (resolve C_reason C_cont c) ρ₂Pre r ∧
    deducedLower I C_reason ρ₂Pre r ≤ deducedLower I (resolve C_reason C_cont c) ρ₂Pre r := by
  rcases propagatesStep_iff.mp hpropReason with ⟨hbox₂, _, hfeas₂, hres₂, _, hdir₂⟩
  have hlt : ρ₂Pre.ℓ r < (deducedLower I C_reason ρ₂Pre r : EReal) :=
    hdir₂.elim (fun s ↦ s.2.1) (fun s ↦ False.elim (lt_asymm ha_reason s.1))
  have hℓ_le : ρ₂Pre.ℓ r ≤ (propBound C_reason ρ₂Pre r : EReal) := by
    by_cases hrI : r ∈ I
    · rw [deducedLower_of_mem _ _ hrI] at hlt
      rcases hℓ_int hrI with hbot | ⟨z, hz⟩
      · rw [hbot]; exact bot_le
      · rw [hz, EReal.coe_lt_coe_iff] at hlt
        have hltz : z < ⌈propBound C_reason ρ₂Pre r⌉ := by exact_mod_cast hlt
        exact hz ▸ EReal.coe_le_coe_iff.mpr (le_of_lt (Int.lt_ceil.mp hltz))
    · rw [deducedLower_of_notMem _ _ hrI] at hlt; exact le_of_lt hlt
  exact propBound_le_resolve_of_pos hcI hcr hpropCont htight hbox₂ hnr hactive hres₂ hfeas₂
    ha_reason hℓ_le ha_agg

/-- Direct `PropagatesStep` specialization of `resolve_le_propBound_of_neg`: when `C_reason`
propagates `x_r` downward in `ρ₂Pre` (with `ρ₂Pre.u r = ⊤` or integral on `r ∈ I`), eliminating a
non-relaxable continuous variable `c` yields at least as strong an upper bound on `x_r`. -/
theorem resolve_le_propBound_of_propagatesStep_neg {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre ρ₂Post : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hpropReason : PropagatesStep I C_reason ρ₂Pre ρ₂Post r)
    (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (ha_reason : C_reason.a r < 0)
    (hu_int : r ∈ I → ρ₂Pre.u r = ⊤ ∨ ∃ z : ℤ, ρ₂Pre.u r = ((z : ℝ) : EReal))
    (ha_agg : (resolve C_reason C_cont c).a r < 0) :
    propBound (resolve C_reason C_cont c) ρ₂Pre r ≤ propBound C_reason ρ₂Pre r ∧
    deducedUpper I (resolve C_reason C_cont c) ρ₂Pre r ≤ deducedUpper I C_reason ρ₂Pre r := by
  rcases propagatesStep_iff.mp hpropReason with ⟨hbox₂, _, hfeas₂, hres₂, _, hdir₂⟩
  have hlt : (deducedUpper I C_reason ρ₂Pre r : EReal) < ρ₂Pre.u r :=
    hdir₂.elim (fun s ↦ False.elim (lt_asymm s.1 ha_reason)) (fun s ↦ s.2.1)
  have hu_ge : (propBound C_reason ρ₂Pre r : EReal) ≤ ρ₂Pre.u r := by
    by_cases hrI : r ∈ I
    · rw [deducedUpper_of_mem _ _ hrI] at hlt
      rcases hu_int hrI with htop | ⟨z, hz⟩
      · rw [htop]; exact le_top
      · rw [hz, EReal.coe_lt_coe_iff] at hlt
        have hltz : ⌊propBound C_reason ρ₂Pre r⌋ < z := by exact_mod_cast hlt
        exact hz ▸ EReal.coe_le_coe_iff.mpr (le_of_lt (Int.floor_lt.mp hltz))
    · rw [deducedUpper_of_notMem _ _ hrI] at hlt; exact le_of_lt hlt
  exact resolve_le_propBound_of_neg hcI hcr hpropCont htight hbox₂ hnr hactive hres₂ hfeas₂
    ha_reason hu_ge ha_agg

/-- Remark 3 (`\label{rem:continuous-reduction}`, `mixedbinary.tex:106-129`): if `0 < C_reason.a r`
propagates `x_r` upward (`0 < propBound C_reason ρ₂Pre r` with `ρ₁Pre.ℓ r = 0`) and
`(resolve C_reason C_cont c).a r ≤ 0`, `resolve C_reason C_cont c` is already infeasible in any
state `ρ` refining `ρ₂Pre` outside `r` with `0 ≤ ρ.ℓ r` (including `ρ₂Pre` itself). -/
theorem rem_continuous_reduction_infeasible {n : Type*} [Fintype n] {I : Set n}
    {C_reason C_cont : LinearConstraint n} {ℓG uG : n → EReal}
    {ρ₁Pre ρ₁Post ρ₂Pre ρ : NodeState n} {c r : n} (hcI : c ∉ I) (hcr : c ≠ r)
    (hpropCont : PropagatesStep I C_cont ρ₁Pre ρ₁Post c) (htight : ρ₁Post.Tightens ρ₂Pre)
    (hbox₂ : IsExtendedBox ρ₂Pre.ℓ ρ₂Pre.u) (hnr : IsNonRelaxable C_reason ℓG uG ρ₂Pre c)
    (hactive : (C_reason.a c < 0 → ρ₂Pre.ℓ c = ρ₁Post.ℓ c ∧ 0 < C_cont.a c) ∧
      (0 < C_reason.a c → ρ₂Pre.u c = ρ₁Post.u c ∧ C_cont.a c < 0))
    (hres₂ : resMaxAct C_reason ρ₂Pre r < ⊤) (ha_reason : 0 < C_reason.a r)
    (hℓ₁_zero : ρ₁Pre.ℓ r = 0) (hpb_pos : 0 < propBound C_reason ρ₂Pre r)
    (ha_agg_np : (resolve C_reason C_cont c).a r ≤ 0) (hboxρ : IsExtendedBox ρ.ℓ ρ.u)
    (hℓρ : 0 ≤ ρ.ℓ r) (hotherρ : ∀ j ≠ r, ρ₂Pre.ℓ j ≤ ρ.ℓ j ∧ ρ.u j ≤ ρ₂Pre.u j) :
    IsInfeasible (resolve C_reason C_cont c) ρ := by
  classical
  rcases resolve_cont_residual_ineq hcI hcr hpropCont htight hbox₂ hnr hactive hres₂ with
    ⟨hα_pos, hβ_pos, _, hres_agg, hineq⟩
  have ha_cont_neg : C_cont.a r < 0 := by
    rw [resolve_a] at ha_agg_np; by_contra hnn
    linarith [add_pos_of_pos_of_nonneg (mul_pos hα_pos ha_reason)
      (mul_nonneg (le_of_lt hβ_pos) (not_lt.mp hnn))]
  have htr₁_zero : (termMaxAct (C_cont.a r) (ρ₁Pre.ℓ r) (ρ₁Pre.u r)).toReal = 0 := by
    have hlu₁ := (isExtendedBox_iff.mp (propagatesStep_iff.mp hpropCont).1 r).1
    rw [termMaxAct_of_neg ha_cont_neg hlu₁, hℓ₁_zero]; simp
  have hκ_pos : 0 < (resolve C_reason C_cont c).rhs -
      (resMaxAct (resolve C_reason C_cont c) ρ₂Pre r).toReal := by
    have hpos_num :=
      (div_pos_iff_of_pos_right ha_reason).mp (propBound_def C_reason ρ₂Pre r ▸ hpb_pos)
    nlinarith [mul_pos hα_pos hpos_num, htr₁_zero]
  rw [isInfeasible_iff_forall_not_satisfies hboxρ]; intro x hx hsat
  have hx_er : ∑ j ∈ Finset.univ.erase r, (resolve C_reason C_cont c).a j * x j ≤
      (resMaxAct (resolve C_reason C_cont c) ρ₂Pre r).toReal := by
    have hcoe := (EReal.coe_toReal (ne_of_lt hres_agg)
      (resMaxAct_ne_bot (resolve C_reason C_cont c) hbox₂ r)).symm
    have hle : ((∑ j ∈ Finset.univ.erase r,
        (resolve C_reason C_cont c).a j * x j : ℝ) : EReal) ≤
        resMaxAct (resolve C_reason C_cont c) ρ₂Pre r := by
      rw [ereal_coe_finset_sum, resMaxAct_eq_sum_erase]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rcases hotherρ j (Finset.ne_of_mem_erase hj) with ⟨hℓj, huj⟩
      rcases (NodeState.mem_localBox_iff.mp hx) j with ⟨hlx, hxu⟩
      exact coe_mul_le_termMaxAct _
        (mem_extendedScalarInterval_iff.mpr ⟨le_trans hℓj hlx, le_trans hxu huj⟩)
    exact EReal.coe_le_coe_iff.mp (hcoe ▸ hle)
  have hxr_np : (resolve C_reason C_cont c).a r * x r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
    ha_agg_np (EReal.coe_le_coe_iff.mp (le_trans hℓρ ((NodeState.mem_localBox_iff.mp hx) r).1))
  have hdot : (resolve C_reason C_cont c).a ⬝ᵥ x =
      (resolve C_reason C_cont c).a r * x r +
        ∑ j ∈ Finset.univ.erase r, (resolve C_reason C_cont c).a j * x j := by
    rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
  linarith [LinearConstraint.satisfies_iff.mp hsat]

end Papers.arxiv_2410_15110
