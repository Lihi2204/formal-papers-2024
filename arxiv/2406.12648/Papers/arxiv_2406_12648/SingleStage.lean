module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munther A. Dahleh, Thibaut Horel, M. Umar
   B. Niazi, "Mitigating Information Asymmetry in Two-Stage Contracts with Non-Myopic Agents",
   arXiv:2406.12648 (v1), https://arxiv.org/abs/2406.12648. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Topology.Homeomorph.Defs
public import Papers.arxiv_2406_12648.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Single-Stage Stackelberg Game and Two-Stage Contract Formulation

Single-stage principal and agent utilities, unique agent best-response homeomorphism and convex
conjugate valuation (Lemma 1), complete-information Stackelberg equilibrium reduction (Lemma 2),
and the two-stage contract under incomplete information with truthful play (Definition 1).

## Main declarations

- `Papers.arxiv_2406_12648.principalUtility`, `Papers.arxiv_2406_12648.agentUtility`:
  single-stage utilities `v_p(u, a) = ρ(a) - u * a` and `v_a(u, a; θ) = u * a - θ * φ(a)`.
- `Papers.arxiv_2406_12648.bestResponse`,
  `Papers.arxiv_2406_12648.IsContractSetting.bestResponseHomeomorph`,
  `Papers.arxiv_2406_12648.IsContractSetting.agentUtility_bestResponse`:
  unique agent best response `a_θ(u) = (φ')⁻¹(u / θ)`, homeomorphism `U ≃ₜ A`, and best-response
  utility `θ * φ⋆(u / θ)`.
- `Papers.arxiv_2406_12648.IsStackelbergEquilibrium`,
  `Papers.arxiv_2406_12648.IsContractSetting.isStackelbergEquilibrium_iff`,
  `Papers.arxiv_2406_12648.IsContractSetting.exists_isStackelbergEquilibrium_iff`:
  Stackelberg equilibrium reduction to `sup_{a ∈ A} [ρ(a) - θ * a * φ'(a)]`.
- `Papers.arxiv_2406_12648.TwoStageContract`, `Papers.arxiv_2406_12648.cumulUtility`,
  `Papers.arxiv_2406_12648.InducesTruthfulPlay`: two-stage contract, cumulative utility `V_a`,
  and truthful play predicate.

## Source correspondence

- `main.tex` (`arXiv:2406.12648v1`, Section 2.2):
  `\label{eq:principal-utility}`, and `\label{eq:truthfulness-def}`.

## Formalization Notes

- Remark 1 in Section 2.2 of `arXiv:2406.12648v1` states that continuity of `\rho` and boundedness
  of `a \mapsto \rho(a) / a` suffice for complete-information Stackelberg equilibrium attainment
  under standing Assumption `\label{assume:main}` (`U \in \{\mathbb{R}, \mathbb{R}_+^*\}`). When
  `U = (0, \infty)` (e.g., `A = U = \Theta = (0, \infty)`, `\phi(a) = a^2 / 2`, `\rho(a) = -a`),
  no Stackelberg equilibrium exists (`counterexample_rem1_pos_domain`); attainment holds when
  `A = \mathbb{R}` and `U = \mathbb{R}` (`exists_isStackelbergEquilibrium_of_isBounded_div`,
  `exists_isStackelbergEquilibrium_of_linear_growth`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2406_12648

/-! ### Single-stage utilities and agent best response -/

/-- Principal's single-stage utility `v_p(u, a) = ρ(a) - u * a`. -/
def principalUtility (ρ : ℝ → ℝ) (u a : ℝ) : ℝ :=
  ρ a - u * a

theorem principalUtility_def (ρ : ℝ → ℝ) (u a : ℝ) :
    principalUtility ρ u a = ρ a - u * a :=
  rfl

/-- Agent's single-stage utility `v_a(u, a; θ) = u * a - θ * φ(a)` for type `θ`. -/
def agentUtility (φ : ℝ → ℝ) (u a θ : ℝ) : ℝ :=
  u * a - θ * φ a

theorem agentUtility_def (φ : ℝ → ℝ) (u a θ : ℝ) :
    agentUtility φ u a θ = u * a - θ * φ a :=
  rfl

/-- Agent's best-response map `a_θ(u) = (φ')⁻¹(u / θ)`. -/
def bestResponse (A : Set ℝ) (φ : ℝ → ℝ) (θ u : ℝ) : ℝ :=
  derivInv A φ (u / θ)

theorem bestResponse_def (A : Set ℝ) (φ : ℝ → ℝ) (θ u : ℝ) :
    bestResponse A φ θ u = derivInv A φ (u / θ) :=
  rfl

namespace IsContractSetting

theorem mul_deriv_mem_U {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ a : ℝ} (hθ : θ ∈ Θ) (ha : a ∈ A) : θ * deriv φ a ∈ U := by
  have hθpos : 0 < θ := h.theta_pos hθ
  have hda : deriv φ a ∈ U := h.deriv_mem_U ha
  rcases h.u_cases with rfl | rfl
  · trivial
  · exact mul_pos hθpos hda

theorem bestResponse_mem_A {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ u : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) : bestResponse A φ θ u ∈ A :=
  h.derivInv_mem_A (h.div_mem_U hu hθ)

theorem deriv_bestResponse {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ u : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) : deriv φ (bestResponse A φ θ u) = u / θ :=
  h.deriv_derivInv (h.div_mem_U hu hθ)

theorem mul_deriv_bestResponse {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ u : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) : θ * deriv φ (bestResponse A φ θ u) = u := by
  have hθne : θ ≠ 0 := (h.theta_pos hθ).ne'
  rw [h.deriv_bestResponse hθ hu, mul_div_cancel₀ u hθne]

theorem bestResponse_mul_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ a : ℝ} (hθ : θ ∈ Θ) (ha : a ∈ A) : bestResponse A φ θ (θ * deriv φ a) = a := by
  have hθne : θ ≠ 0 := (h.theta_pos hθ).ne'
  rw [bestResponse_def, mul_div_cancel_left₀ (deriv φ a) hθne, h.derivInv_deriv ha]

/-- **Lemma 1 (best-response optimality)**: `a_θ(u)` maximizes `a ↦ v_a(u, a; θ)` over `A`. -/
theorem bestResponse_isMaxOn {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ u : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) :
    IsMaxOn (fun a ↦ agentUtility φ u a θ) A (bestResponse A φ θ u) := by
  intro a ha
  set aStar := bestResponse A φ θ u
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu
  have hθpos : 0 < θ := h.theta_pos hθ
  have hconv := add_deriv_mul_sub_le_of_convexOn h.isOpen_A h.strictConvex_phi.convexOn
    h.diff_phi ha haStar
  rw [h.deriv_bestResponse hθ hu] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hθpos.le
  have hsimp : θ * (φ aStar + u / θ * (a - aStar)) = θ * φ aStar + u * (a - aStar) := by
    have hθne : θ ≠ 0 := hθpos.ne'
    field_simp
  rw [hsimp] at hmul
  simp only [Set.mem_ofPred_eq, agentUtility_def]
  linarith

/-- Strict optimality of `a_θ(u)` among all `a ∈ A` with `a ≠ a_θ(u)`. -/
theorem agentUtility_lt_bestResponse {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u a : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) (ha : a ∈ A)
    (hne : a ≠ bestResponse A φ θ u) :
    agentUtility φ u a θ < agentUtility φ u (bestResponse A φ θ u) θ := by
  set aStar := bestResponse A φ θ u
  have haStar : aStar ∈ A := h.bestResponse_mem_A hθ hu
  have hθpos : 0 < θ := h.theta_pos hθ
  have hconv := add_deriv_mul_sub_lt_of_strictConvexOn h.isOpen_A h.strictConvex_phi
    h.diff_phi ha haStar hne
  rw [h.deriv_bestResponse hθ hu] at hconv
  have hmul := mul_lt_mul_of_pos_left hconv hθpos
  have hsimp : θ * (φ aStar + u / θ * (a - aStar)) = θ * φ aStar + u * (a - aStar) := by
    have hθne : θ ≠ 0 := hθpos.ne'
    field_simp
  rw [hsimp] at hmul
  simp only [agentUtility_def]
  linarith

/-- **Lemma 1 (uniqueness)**: `a_θ(u)` is the unique maximizer of `v_a(u, ·; θ)` on `A`. -/
theorem bestResponse_unique {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ u a : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) (ha : a ∈ A)
    (hmax : IsMaxOn (fun a' ↦ agentUtility φ u a' θ) A a) :
    a = bestResponse A φ θ u := by
  by_contra hne
  have hlt := h.agentUtility_lt_bestResponse hθ hu ha hne
  have hle := hmax (h.bestResponse_mem_A hθ hu)
  simp only [Set.mem_ofPred_eq] at hle
  linarith

/-- **Lemma 1 (homeomorphism)**: for every `θ ∈ Θ`, `a_θ` induces a homeomorphism `U ≃ₜ A`
with inverse `a ↦ θ * deriv φ a`. -/
def bestResponseHomeomorph {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    {θ : ℝ} (hθ : θ ∈ Θ) : U ≃ₜ A where
  toFun u := ⟨bestResponse A φ θ u.1, h.bestResponse_mem_A hθ u.2⟩
  invFun a := ⟨θ * deriv φ a.1, h.mul_deriv_mem_U hθ a.2⟩
  left_inv u := Subtype.ext (h.mul_deriv_bestResponse hθ u.2)
  right_inv a := Subtype.ext (h.bestResponse_mul_deriv hθ a.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : (fun u : U ↦ bestResponse A φ θ u.1) =
        (fun v : U ↦ (h.derivHomeomorph.symm v : ℝ)) ∘
          (fun u : U ↦ ⟨u.1 / θ, h.div_mem_U u.2 hθ⟩) := by
      funext u
      simp [bestResponse_def]
    rw [hcomp]
    refine Continuous.comp (continuous_subtype_val.comp h.derivHomeomorph.symm.continuous) ?_
    exact Continuous.subtype_mk (continuous_subtype_val.div_const θ) _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hcomp : (fun a : A ↦ θ * deriv φ a.1) =
        (fun a : A ↦ θ * (h.derivHomeomorph a : ℝ)) := by
      funext a
      simp
    rw [hcomp]
    exact continuous_const.mul (continuous_subtype_val.comp h.derivHomeomorph.continuous)

@[simp]
theorem bestResponseHomeomorph_apply {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ : ℝ} (hθ : θ ∈ Θ) (u : U) :
    (h.bestResponseHomeomorph hθ u : ℝ) = bestResponse A φ θ u.1 :=
  rfl

@[simp]
theorem bestResponseHomeomorph_symm_apply {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ : ℝ} (hθ : θ ∈ Θ) (a : A) :
    ((h.bestResponseHomeomorph hθ).symm a : ℝ) = θ * deriv φ a.1 :=
  rfl

/-- **Lemma 1 (best-response utility)**: `v_a(u, a_θ(u); θ) = θ * φ⋆(u / θ)` in `EReal`. -/
theorem agentUtility_bestResponse {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) :
    (agentUtility φ u (bestResponse A φ θ u) θ : EReal) =
      (θ : EReal) * convexConj A φ (u / θ) := by
  have huθ : u / θ ∈ U := h.div_mem_U hu hθ
  have hθne : θ ≠ 0 := (h.theta_pos hθ).ne'
  rw [h.convexConj_eq_of_mem huθ, ← EReal.coe_mul]
  congr 1
  simp only [agentUtility_def, bestResponse_def]
  field_simp

/-- Real-valued version of Lemma 1's best-response utility identity. -/
theorem agentUtility_bestResponse_eq_toReal {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) {θ u : ℝ} (hθ : θ ∈ Θ) (hu : u ∈ U) :
    agentUtility φ u (bestResponse A φ θ u) θ = θ * (convexConj A φ (u / θ)).toReal := by
  have huθ : u / θ ∈ U := h.div_mem_U hu hθ
  have hθne : θ ≠ 0 := (h.theta_pos hθ).ne'
  rw [h.toReal_convexConj_eq huθ]
  simp only [agentUtility_def, bestResponse_def]
  field_simp

end IsContractSetting

/-! ### Complete-information Stackelberg equilibrium (Lemma 2) -/

/-- A pair `(u_e, a_e) ∈ U × A` is a complete-information Stackelberg equilibrium at type `θ`
if `a_e = a_θ(u_e)` is the agent's best response and `u_e` maximizes the principal's
anticipated utility `u ↦ v_p(u, a_θ(u))` over `U`. -/
def IsStackelbergEquilibrium (A U : Set ℝ) (ρ φ : ℝ → ℝ) (θ u_e a_e : ℝ) : Prop :=
  u_e ∈ U ∧ a_e ∈ A ∧ a_e = bestResponse A φ θ u_e ∧
    IsMaxOn (fun u ↦ principalUtility ρ u (bestResponse A φ θ u)) U u_e

theorem isStackelbergEquilibrium_def (A U : Set ℝ) (ρ φ : ℝ → ℝ) (θ u_e a_e : ℝ) :
    IsStackelbergEquilibrium A U ρ φ θ u_e a_e ↔
      u_e ∈ U ∧ a_e ∈ A ∧ a_e = bestResponse A φ θ u_e ∧
        IsMaxOn (fun u ↦ principalUtility ρ u (bestResponse A φ θ u)) U u_e :=
  Iff.rfl

namespace IsContractSetting

/-- **Lemma 2 (characterization of Stackelberg equilibria)**: `(u_e, a_e)` is a complete-information
Stackelberg equilibrium at `θ ∈ Θ` iff `a_e ∈ A` maximizes `a ↦ ρ(a) - θ * a * φ'(a)` over `A`
and `u_e = θ * φ'(a_e)`. -/
theorem isStackelbergEquilibrium_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (ρ : ℝ → ℝ) {θ u_e a_e : ℝ} (hθ : θ ∈ Θ) :
    IsStackelbergEquilibrium A U ρ φ θ u_e a_e ↔
      a_e ∈ A ∧ IsMaxOn (fun a ↦ ρ a - θ * a * deriv φ a) A a_e ∧
        u_e = θ * deriv φ a_e := by
  rw [isStackelbergEquilibrium_def]
  constructor
  · rintro ⟨hu_e, ha_e, rfl, hmax⟩
    refine ⟨ha_e, fun a ha ↦ ?_, (h.mul_deriv_bestResponse hθ hu_e).symm⟩
    have hle := hmax (h.mul_deriv_mem_U hθ ha)
    simp only [Set.mem_ofPred_eq, principalUtility_def] at hle ⊢
    rw [h.bestResponse_mul_deriv hθ ha] at hle
    have hid : u_e * bestResponse A φ θ u_e =
        θ * bestResponse A φ θ u_e * deriv φ (bestResponse A φ θ u_e) := by
      calc
        u_e * bestResponse A φ θ u_e =
            (θ * deriv φ (bestResponse A φ θ u_e)) * bestResponse A φ θ u_e := by
          rw [h.mul_deriv_bestResponse hθ hu_e]
        _ = θ * bestResponse A φ θ u_e * deriv φ (bestResponse A φ θ u_e) := by ring
    have hid2 : (θ * deriv φ a) * a = θ * a * deriv φ a := by ring
    linarith
  · rintro ⟨ha_e, hmax, rfl⟩
    have hu_e : θ * deriv φ a_e ∈ U := h.mul_deriv_mem_U hθ ha_e
    have ha_br : a_e = bestResponse A φ θ (θ * deriv φ a_e) :=
      (h.bestResponse_mul_deriv hθ ha_e).symm
    refine ⟨hu_e, ha_e, ha_br, fun u hu ↦ ?_⟩
    have hle := hmax (h.bestResponse_mem_A hθ hu)
    simp only [Set.mem_ofPred_eq, principalUtility_def] at hle ⊢
    rw [← ha_br]
    have hid1 : (θ * deriv φ a_e) * a_e = θ * a_e * deriv φ a_e := by ring
    have hid2 : u * bestResponse A φ θ u =
        θ * bestResponse A φ θ u * deriv φ (bestResponse A φ θ u) := by
      calc
        u * bestResponse A φ θ u =
            (θ * deriv φ (bestResponse A φ θ u)) * bestResponse A φ θ u := by
          rw [h.mul_deriv_bestResponse hθ hu]
        _ = θ * bestResponse A φ θ u * deriv φ (bestResponse A φ θ u) := by ring
    linarith

/-- **Lemma 2 (existence equivalence)**: the single-stage game has a complete-information
Stackelberg equilibrium at `θ ∈ Θ` iff `a ↦ ρ(a) - θ * a * φ'(a)` attains its maximum on `A`. -/
theorem exists_isStackelbergEquilibrium_iff {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (ρ : ℝ → ℝ) {θ : ℝ} (hθ : θ ∈ Θ) :
    (∃ u_e a_e, IsStackelbergEquilibrium A U ρ φ θ u_e a_e) ↔
      ∃ a_e ∈ A, IsMaxOn (fun a ↦ ρ a - θ * a * deriv φ a) A a_e := by
  constructor
  · rintro ⟨u_e, a_e, hst⟩
    obtain ⟨ha_e, hmax, _⟩ := (h.isStackelbergEquilibrium_iff ρ hθ).1 hst
    exact ⟨a_e, ha_e, hmax⟩
  · rintro ⟨a_e, ha_e, hmax⟩
    exact ⟨θ * deriv φ a_e, a_e, (h.isStackelbergEquilibrium_iff ρ hθ).2 ⟨ha_e, hmax, rfl⟩⟩

/-- **Remark 1 (attainment under linear growth bound on `ℝ`)**: when `A = ℝ` and `U = ℝ`, if `ρ`
is continuous and `|ρ(a)| ≤ C * |a| + C` for some `C ≥ 0`, then a complete-information Stackelberg
equilibrium exists for every `θ ∈ Θ`. -/
theorem exists_isStackelbergEquilibrium_of_linear_growth {Θ : Set ℝ} {φ ρ : ℝ → ℝ}
    (h : IsContractSetting Set.univ Set.univ Θ φ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hρ : Continuous ρ) {C : ℝ} (hC : ∀ a : ℝ, |ρ a| ≤ C * |a| + C) :
    ∃ u_e a_e, IsStackelbergEquilibrium Set.univ Set.univ ρ φ θ u_e a_e := by
  rw [h.exists_isStackelbergEquilibrium_iff ρ hθ]
  have hθpos : 0 < θ := h.theta_pos hθ
  let obj : ℝ → ℝ := fun a ↦ ρ a - θ * a * deriv φ a
  have hderiv_cont : Continuous (deriv φ) :=
    continuousOn_univ.1 h.continuousOn_deriv
  have hobj_cont : Continuous obj :=
    hρ.sub ((continuous_const.mul continuous_id).mul hderiv_cont)
  have hmono : StrictMono (deriv φ) :=
    strictMonoOn_univ.1 h.strictMonoOn_deriv
  obtain ⟨aPos, _, haPos⟩ :=
    h.deriv_image.symm.subset (mem_univ ((2 * C + |ρ 0| + 1) / θ + 1))
  obtain ⟨aNeg, _, haNeg⟩ :=
    h.deriv_image.symm.subset (mem_univ (-((2 * C + |ρ 0| + 1) / θ + 1)))
  set R := max (max |aPos| |aNeg|) 1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have haPos_le : aPos ≤ R := (le_abs_self aPos).trans ((le_max_left _ _).trans (le_max_left _ _))
  have haNeg_ge : -R ≤ aNeg := by
    have h1 : -aNeg ≤ |aNeg| := neg_le_abs aNeg
    have h2 : |aNeg| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
    linarith
  obtain ⟨aMax, _, haMax⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMaxOn
    ⟨0, ⟨neg_nonpos.2 hRpos.le, hRpos.le⟩⟩ hobj_cont.continuousOn
  refine ⟨aMax, mem_univ aMax, fun a _ ↦ ?_⟩
  by_cases haR : a ∈ Icc (-R) R
  · exact haMax haR
  · have hge0 : ρ 0 ≤ obj aMax := by
      have h0 := haMax ⟨neg_nonpos.2 hRpos.le, hRpos.le⟩
      simpa [obj] using h0
    have habs0 : -|ρ 0| ≤ ρ 0 := neg_abs_le (ρ 0)
    have hC0 : 0 ≤ C := by
      have h0 := hC 0
      simp only [abs_zero, mul_zero, zero_add] at h0
      exact (abs_nonneg (ρ 0)).trans h0
    rw [mem_Icc, not_and_or, not_le, not_le] at haR
    rcases haR with ha_lt | ha_gt
    · have ha_neg : a < 0 := ha_lt.trans (neg_lt_zero.2 hRpos)
      have hda_le : deriv φ a ≤ -((2 * C + |ρ 0| + 1) / θ + 1) := by
        have hlt : a < aNeg := ha_lt.trans_le haNeg_ge
        exact (hmono hlt).le.trans_eq haNeg
      have hmul1 : θ * (-a) * ((2 * C + |ρ 0| + 1) / θ + 1) ≤ θ * a * deriv φ a := by
        have h1 : (2 * C + |ρ 0| + 1) / θ + 1 ≤ -deriv φ a := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hθpos (neg_pos.2 ha_neg)).le
        nlinarith
      have hsimp : θ * (-a) * ((2 * C + |ρ 0| + 1) / θ + 1) =
          C * (-a) + C * (-a) + |ρ 0| * (-a) + (-a) + θ * (-a) := by
        have hθne : θ ≠ 0 := hθpos.ne'
        field_simp
        ring
      rw [hsimp] at hmul1
      have hρ_le : ρ a ≤ C * (-a) + C := by
        have h1 := (le_abs_self (ρ a)).trans (hC a)
        rwa [abs_of_neg ha_neg] at h1
      have hR1 : 1 ≤ -a := by linarith [le_max_right (max |aPos| |aNeg|) 1]
      have h1 : C ≤ C * (-a) := le_mul_of_one_le_right hC0 hR1
      have h2 : |ρ 0| ≤ |ρ 0| * (-a) := le_mul_of_one_le_right (abs_nonneg _) hR1
      have h3 : 0 ≤ θ * (-a) := mul_nonneg hθpos.le (neg_pos.2 ha_neg).le
      have hobj_lt : obj a ≤ ρ 0 := by
        dsimp only [obj]
        linarith
      exact hobj_lt.trans hge0
    · have ha_pos : 0 < a := hRpos.trans ha_gt
      have hda_ge : (2 * C + |ρ 0| + 1) / θ + 1 ≤ deriv φ a := by
        have hlt : aPos < a := haPos_le.trans_lt ha_gt
        exact haPos.symm.le.trans (hmono hlt).le
      have hmul1 : θ * a * ((2 * C + |ρ 0| + 1) / θ + 1) ≤ θ * a * deriv φ a :=
        mul_le_mul_of_nonneg_left hda_ge (mul_pos hθpos ha_pos).le
      have hsimp : θ * a * ((2 * C + |ρ 0| + 1) / θ + 1) =
          C * a + C * a + |ρ 0| * a + a + θ * a := by
        have hθne : θ ≠ 0 := hθpos.ne'
        field_simp
        ring
      rw [hsimp] at hmul1
      have hρ_le : ρ a ≤ C * a + C := by
        have h1 := (le_abs_self (ρ a)).trans (hC a)
        rwa [abs_of_pos ha_pos] at h1
      have hR1 : 1 ≤ a := by linarith [le_max_right (max |aPos| |aNeg|) 1]
      have h1 : C ≤ C * a := le_mul_of_one_le_right hC0 hR1
      have h2 : |ρ 0| ≤ |ρ 0| * a := le_mul_of_one_le_right (abs_nonneg _) hR1
      have h3 : 0 ≤ θ * a := mul_nonneg hθpos.le ha_pos.le
      have hobj_lt : obj a ≤ ρ 0 := by
        dsimp only [obj]
        linarith
      exact hobj_lt.trans hge0

/-- **Remark 1 (attainment when `a ↦ ρ(a) / a` is bounded)**: when `A = ℝ` and `U = ℝ`, if `ρ`
is continuous and `a ↦ ρ(a) / a` is bounded on `ℝ`, then a complete-information Stackelberg
equilibrium exists for every `θ ∈ Θ`. -/
theorem exists_isStackelbergEquilibrium_of_isBounded_div {Θ : Set ℝ} {φ ρ : ℝ → ℝ}
    (h : IsContractSetting Set.univ Set.univ Θ φ) {θ : ℝ} (hθ : θ ∈ Θ)
    (hρ : Continuous ρ) (hbdd : Bornology.IsBounded (Set.range fun a : ℝ ↦ ρ a / a)) :
    ∃ u_e a_e, IsStackelbergEquilibrium Set.univ Set.univ ρ φ θ u_e a_e := by
  obtain ⟨M, hM⟩ := Metric.isBounded_iff_subset_closedBall 0 |>.1 hbdd
  set C := max M |ρ 0|
  refine h.exists_isStackelbergEquilibrium_of_linear_growth hθ hρ (C := C) fun a ↦ ?_
  by_cases ha : a = 0
  · subst ha
    simp [C]
  · have hdiv : |ρ a / a| ≤ M := by
      have hmem := hM (mem_range_self a)
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have hmul : |ρ a| = |ρ a / a| * |a| := by
      rw [← abs_mul, div_mul_cancel₀ (ρ a) ha]
    have hMC : |ρ a / a| ≤ C := hdiv.trans (le_max_left _ _)
    have hC0 : 0 ≤ C := (abs_nonneg (ρ 0)).trans (le_max_right _ _)
    calc
      |ρ a| = |ρ a / a| * |a| := hmul
      _ ≤ C * |a| := mul_le_mul_of_nonneg_right hMC (abs_nonneg a)
      _ ≤ C * |a| + C := le_add_of_nonneg_right hC0

end IsContractSetting

/-- Counterexample showing that Remark 1's equilibrium attainment fails when `U = (0, ∞)`: on
`A = U = Θ = (0, ∞)` with `φ(a) = a ^ 2 / 2` and `ρ(a) = -a`, `ρ` is continuous and
`a ↦ ρ(a) / a` is bounded on `ℝ`, yet no complete-information Stackelberg equilibrium exists
for any `θ ∈ (0, ∞)`. -/
theorem counterexample_rem1_pos_domain :
    IsContractSetting (Set.Ioi 0) (Set.Ioi 0) (Set.Ioi 0) (fun a ↦ a ^ 2 / 2) ∧
      Continuous (fun a : ℝ ↦ -a) ∧
      Bornology.IsBounded (Set.range fun a : ℝ ↦ (-a) / a) ∧
      ∀ θ ∈ Set.Ioi (0 : ℝ),
        ¬ ∃ u_e a_e, IsStackelbergEquilibrium (Set.Ioi 0) (Set.Ioi 0) (fun a ↦ -a)
          (fun a ↦ a ^ 2 / 2) θ u_e a_e := by
  refine ⟨isContractSetting_halfSq_pos, continuous_neg, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun y hy ↦ ?_⟩
    rcases hy with ⟨a, rfl⟩
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    dsimp only
    by_cases ha : a = 0
    · subst ha
      norm_num
    · rw [neg_div, div_self ha]
      norm_num
  · intro θ hθ ⟨u_e, a_e, hst⟩
    rw [isContractSetting_halfSq_pos.isStackelbergEquilibrium_iff _ hθ] at hst
    rcases hst with ⟨ha_e, hmax, _⟩
    have ha_pos : 0 < a_e := ha_e
    have hhalf_mem : a_e / 2 ∈ Set.Ioi (0 : ℝ) := half_pos ha_pos
    have hle := hmax hhalf_mem
    simp only [Set.mem_ofPred_eq] at hle
    have hd : ∀ x : ℝ, deriv (fun a : ℝ ↦ a ^ 2 / 2) x = x := fun x ↦ by
      have hsq_eq : (fun a : ℝ ↦ a ^ 2 / 2) = fun a : ℝ ↦ a * a / 2 := by
        ext a
        ring
      rw [hsq_eq]
      exact (by simpa using ((hasDerivAt_id x).mul (hasDerivAt_id x)).div_const 2 :
        HasDerivAt (fun a : ℝ ↦ a * a / 2) x x).deriv
    rw [hd, hd] at hle
    have hθ_pos : 0 < θ := hθ
    have hsq : 0 < θ * a_e ^ 2 := by positivity
    linarith

/-- **Remark 2 (ex-ante expected principal utility)**: when the agent's type `θ` is distributed
according to a prior measure `μ` over `Θ`, the principal's ex-ante expected utility for offering
incentive `u` is `∫ θ in Θ, principalUtility ρ u (bestResponse A φ θ u) ∂μ`. -/
def exAntePrincipalUtility (A : Set ℝ) (ρ φ : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ)
    (Θ : Set ℝ) (u : ℝ) : ℝ :=
  ∫ θ in Θ, principalUtility ρ u (bestResponse A φ θ u) ∂μ

theorem exAntePrincipalUtility_def (A : Set ℝ) (ρ φ : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ)
    (Θ : Set ℝ) (u : ℝ) :
    exAntePrincipalUtility A ρ φ μ Θ u =
      ∫ θ in Θ, principalUtility ρ u (bestResponse A φ θ u) ∂μ :=
  rfl

theorem exAntePrincipalUtility_eq_integral_deriv {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (ρ : ℝ → ℝ) (μ : MeasureTheory.Measure ℝ)
    (hΘ : MeasurableSet Θ) {u : ℝ} (hu : u ∈ U) :
    exAntePrincipalUtility A ρ φ μ Θ u =
      ∫ θ in Θ, (ρ (bestResponse A φ θ u) -
        θ * bestResponse A φ θ u * deriv φ (bestResponse A φ θ u)) ∂μ := by
  rw [exAntePrincipalUtility_def]
  refine MeasureTheory.integral_congr_ae (MeasureTheory.ae_restrict_of_forall_mem hΘ fun θ hθ ↦ ?_)
  simp only [principalUtility_def]
  have hid : u * bestResponse A φ θ u =
      θ * bestResponse A φ θ u * deriv φ (bestResponse A φ θ u) := by
    calc
      u * bestResponse A φ θ u =
          (θ * deriv φ (bestResponse A φ θ u)) * bestResponse A φ θ u := by
        rw [h.mul_deriv_bestResponse hθ hu]
      _ = θ * bestResponse A φ θ u * deriv φ (bestResponse A φ θ u) := by ring
  rw [hid]

/-! ### Two-stage contract and truthful play -/

/-- A two-stage principal-agent contract without second-stage observation, consisting of a
first-stage marginal incentive `u₁ : ℝ` and a second-stage incentive schedule `u₂ : ℝ → ℝ`. -/
@[ext]
structure TwoStageContract where
  /-- First-stage marginal incentive `u₁`. -/
  u₁ : ℝ
  /-- Second-stage incentive schedule `u₂ : ℝ → ℝ`. -/
  u₂ : ℝ → ℝ

/-- Cumulative utility `V_a(a₁) = u₁ * a₁ - θ * φ(a₁) + θ * φ⋆(u₂(a₁) / θ)` of a non-myopic
agent of type `θ` playing `a₁` in stage 1 and best-responding in stage 2. -/
def cumulUtility (A : Set ℝ) (φ : ℝ → ℝ) (c : TwoStageContract) (θ a₁ : ℝ) : EReal :=
  ((c.u₁ * a₁ - θ * φ a₁ : ℝ) : EReal) + (θ : EReal) * convexConj A φ (c.u₂ a₁ / θ)

theorem cumulUtility_def (A : Set ℝ) (φ : ℝ → ℝ) (c : TwoStageContract) (θ a₁ : ℝ) :
    cumulUtility A φ c θ a₁ =
      ((c.u₁ * a₁ - θ * φ a₁ : ℝ) : EReal) + (θ : EReal) * convexConj A φ (c.u₂ a₁ / θ) :=
  rfl

/-- Real-valued cumulative utility `V_a(a₁)` when `u₂(a₁) / θ ∈ U`. -/
def cumulUtilityReal (A : Set ℝ) (φ : ℝ → ℝ) (c : TwoStageContract) (θ a₁ : ℝ) : ℝ :=
  c.u₁ * a₁ - θ * φ a₁ + θ * (convexConj A φ (c.u₂ a₁ / θ)).toReal

theorem cumulUtilityReal_def (A : Set ℝ) (φ : ℝ → ℝ) (c : TwoStageContract) (θ a₁ : ℝ) :
    cumulUtilityReal A φ c θ a₁ =
      c.u₁ * a₁ - θ * φ a₁ + θ * (convexConj A φ (c.u₂ a₁ / θ)).toReal :=
  rfl

namespace IsContractSetting

theorem cumulUtility_eq_coe {A U Θ : Set ℝ} {φ : ℝ → ℝ} (h : IsContractSetting A U Θ φ)
    (c : TwoStageContract) {θ a₁ : ℝ} (hθ : θ ∈ Θ) (hu₂ : c.u₂ a₁ ∈ U) :
    cumulUtility A φ c θ a₁ = (cumulUtilityReal A φ c θ a₁ : EReal) := by
  have huθ : c.u₂ a₁ / θ ∈ U := h.div_mem_U hu₂ hθ
  rw [cumulUtility_def, cumulUtilityReal_def, EReal.coe_add, EReal.coe_mul,
    h.coe_toReal_convexConj huθ]

end IsContractSetting

/-- **Definition 1 (truthful play)**: the two-stage contract `c` induces truthful play if for every
type `θ ∈ Θ`, playing the myopic first-stage best response `a_θ(u₁)` maximizes `V_a` over `A`. -/
def InducesTruthfulPlay (A : Set ℝ) (φ : ℝ → ℝ) (Θ : Set ℝ) (c : TwoStageContract) : Prop :=
  ∀ θ ∈ Θ, ∀ a₁ ∈ A, cumulUtility A φ c θ a₁ ≤ cumulUtility A φ c θ (bestResponse A φ θ c.u₁)

theorem inducesTruthfulPlay_def (A : Set ℝ) (φ : ℝ → ℝ) (Θ : Set ℝ) (c : TwoStageContract) :
    InducesTruthfulPlay A φ Θ c ↔
      ∀ θ ∈ Θ, ∀ a₁ ∈ A,
        cumulUtility A φ c θ a₁ ≤ cumulUtility A φ c θ (bestResponse A φ θ c.u₁) :=
  Iff.rfl

namespace IsContractSetting

theorem inducesTruthfulPlay_iff_real {A U Θ : Set ℝ} {φ : ℝ → ℝ}
    (h : IsContractSetting A U Θ φ) (c : TwoStageContract)
    (hu₁ : c.u₁ ∈ U) (hu₂ : ∀ a ∈ A, c.u₂ a ∈ U) :
    InducesTruthfulPlay A φ Θ c ↔
      ∀ θ ∈ Θ, ∀ a₁ ∈ A,
        cumulUtilityReal A φ c θ a₁ ≤ cumulUtilityReal A φ c θ (bestResponse A φ θ c.u₁) := by
  refine forall₂_congr fun θ hθ ↦ forall₂_congr fun a₁ ha₁ ↦ ?_
  have haStar : bestResponse A φ θ c.u₁ ∈ A := h.bestResponse_mem_A hθ hu₁
  rw [h.cumulUtility_eq_coe c hθ (hu₂ a₁ ha₁), h.cumulUtility_eq_coe c hθ (hu₂ _ haStar),
    EReal.coe_le_coe_iff]

end IsContractSetting

end Papers.arxiv_2406_12648
