module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.CHSHScenario
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Fine's Characterization and CHSH Bell Inequality System

Formalizes Fine's theorem (`eq:CHSHineq`) on the CHSH scenario $(X, \Delta_{\mathbb{Z}_2})$,
showing that the eight CHSH inequalities `chshInequalities` form a complete
`IsBellInequalitySystem`, and proving contextuality of all eight PR boxes `prBoxFamily`.

## Main declarations

- `Papers.arxiv_2412_10963.chshInequalities_holds_of_isNoncontextual`: necessity of CHSH
  inequalities for noncontextuality.
- `Papers.arxiv_2412_10963.isContextual_prBoxFamily`,
  `Papers.arxiv_2412_10963.isContextual_prBox`: contextuality of all eight PR boxes.
- `Papers.arxiv_2412_10963.isNoncontextual_chsh_iff`: Fine's necessary and sufficient
  characterization of noncontextuality on the CHSH scenario.
- `Papers.arxiv_2412_10963.isBellInequality_chshInequalities`,
  `Papers.arxiv_2412_10963.isBellInequalitySystem_chsh`: completeness of the CHSH Bell
  inequality system.

## Source correspondence

- Sections 2.2–2.3 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite


private local instance instFintypeDeltaZMod2Fine (n : ℕ) : Fintype ((deltaZMod 2) _⦋n⦌) :=
  inferInstanceAs (Fintype (Fin (n + 1) → ZMod 2))

private local instance instDecidableEqDeltaZMod2Fine (n : ℕ) :
    DecidableEq ((deltaZMod 2) _⦋n⦌) :=
  inferInstanceAs (DecidableEq (Fin (n + 1) → ZMod 2))

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma deltaZMod1_eq_iff {m : ℕ} {a b c d : ZMod m} :
    deltaZMod1 a b = deltaZMod1 c d ↔ a = c ∧ b = d :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
   fun ⟨h1, h2⟩ ↦ funext fun i ↦ by fin_cases i <;> simp [h1, h2]⟩

private lemma deltaZMod1_eta {m : ℕ} (y : (deltaZMod m) _⦋1⦌) : y = deltaZMod1 (y 0) (y 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma zmod4_ne_01 : (0 : ZMod 4) ≠ 1 := by decide
private lemma zmod4_ne_02 : (0 : ZMod 4) ≠ 2 := by decide
private lemma zmod4_ne_03 : (0 : ZMod 4) ≠ 3 := by decide
private lemma zmod4_ne_12 : (1 : ZMod 4) ≠ 2 := by decide
private lemma zmod4_ne_13 : (1 : ZMod 4) ≠ 3 := by decide
private lemma zmod4_ne_23 : (2 : ZMod 4) ≠ 3 := by decide

private lemma zmod4_cases (e : ZMod 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### 4. Fine's Characterization of Noncontextuality on the CHSH Scenario -/

private lemma bellInequality_lhs_thetaMap {X Y : SSet.{0}} (I : BellInequality X Y)
    (P : Convexity.StdSimplex ℝ (X ⟶ Y)) :
    I.lhs (thetaMap X Y P) = P.weights.sum fun φ w ↦ w * I.lhs (detDist φ) := by
  have haux : ∀ L : List (BellTerm X Y),
      (L.map fun t ↦ t.coeff * (thetaMap X Y P).prob t.meas t.out).sum =
        P.weights.sum fun φ w ↦
          w * (L.map fun t ↦ t.coeff * (detDist φ).prob t.meas t.out).sum := by
    intro L
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      have hterm : (thetaMap X Y P).prob t.meas t.out =
          P.weights.sum fun φ w ↦ w * (detDist φ).prob t.meas t.out := by
        rw [thetaMap_def, Convexity.StdSimplex.affineMapMk_apply, sDist.prob_iConvexComb]
      rw [hterm, Finsupp.mul_sum, ← Finsupp.sum_add]
      exact Finsupp.sum_congr fun φ _ ↦ by ring
  simpa only [BellInequality.lhs_def] using haux I.terms

private lemma chshCorr_detDist (f : ZMod 4 → ZMod 2) (e : ZMod 4) :
    chshCorr (detDist ((chshDeltaHomEquiv 2).symm f)) e =
      if f e = f (e + 1) then (1 : ℝ) else 0 := by
  rw [chshCorr_def, detDist_prob, detDist_prob, chshDeltaHomEquiv_symm_app_edge]
  rcases zmod2_eq_zero_or_one (f e) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (f (e + 1)) with h1 | h1 <;>
    simp [h0, h1, deltaZMod1_eq_iff]

private lemma chshExpr_detDist_bounds (f : ZMod 4 → ZMod 2) (k : ZMod 4) :
    0 ≤ chshExpr k (detDist ((chshDeltaHomEquiv 2).symm f)) ∧
      chshExpr k (detDist ((chshDeltaHomEquiv 2).symm f)) ≤ 2 := by
  have hsum : ∀ (a₀ a₁ a₂ a₃ : ZMod 2),
      let c₀ : ℝ := if a₀ = a₁ then 1 else 0
      let c₁ : ℝ := if a₁ = a₂ then 1 else 0
      let c₂ : ℝ := if a₂ = a₃ then 1 else 0
      let c₃ : ℝ := if a₃ = a₀ then 1 else 0
      (0 ≤ c₀ + c₁ + c₂ - c₃ ∧ c₀ + c₁ + c₂ - c₃ ≤ 2) ∧
        (0 ≤ c₀ + c₁ - c₂ + c₃ ∧ c₀ + c₁ - c₂ + c₃ ≤ 2) ∧
        (0 ≤ c₀ - c₁ + c₂ + c₃ ∧ c₀ - c₁ + c₂ + c₃ ≤ 2) ∧
        (0 ≤ -c₀ + c₁ + c₂ + c₃ ∧ -c₀ + c₁ + c₂ + c₃ ≤ 2) := fun a₀ a₁ a₂ a₃ ↦ by
    rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₃ with rfl | rfl <;> norm_num
  have hinst := hsum (f 0) (f 1) (f 2) (f 3)
  rw [chshExpr_def, chshCorr_detDist, chshCorr_detDist, chshCorr_detDist, chshCorr_detDist,
    zero_add, show (1 : ZMod 4) + 1 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
    show (3 : ZMod 4) + 1 = 0 by decide]
  rcases zmod4_cases k with rfl | rfl | rfl | rfl <;>
    simp only [zmod4_ne_01, zmod4_ne_02, zmod4_ne_03, zmod4_ne_12, zmod4_ne_13, zmod4_ne_23,
      zmod4_ne_01.symm, zmod4_ne_02.symm, zmod4_ne_03.symm, zmod4_ne_12.symm, zmod4_ne_13.symm,
      zmod4_ne_23.symm, ↓reduceIte]
  · exact ⟨by linarith [hinst.2.2.2.1], by linarith [hinst.2.2.2.2]⟩
  · exact ⟨by linarith [hinst.2.2.1.1], by linarith [hinst.2.2.1.2]⟩
  · exact ⟨by linarith [hinst.2.1.1], by linarith [hinst.2.1.2]⟩
  · exact ⟨by linarith [hinst.1.1], by linarith [hinst.1.2]⟩

/-- Every noncontextual distribution on the CHSH scenario satisfies all eight CHSH Bell
inequalities. -/
theorem chshInequalities_holds_of_isNoncontextual {p : sDist chshSSet (deltaZMod 2)}
    (hp : IsNoncontextual p) (r : Fin 8) : (chshInequalities r).Holds p := by
  rw [isNoncontextual_iff] at hp
  rcases hp with ⟨P, rfl⟩
  rw [BellInequality.holds_iff, bellInequality_lhs_thetaMap]
  have hdet : ∀ φ : chshSSet ⟶ deltaZMod 2,
      (chshInequalities r).lhs (detDist φ) ≤ (chshInequalities r).bound := fun φ ↦ by
    rw [← (chshDeltaHomEquiv 2).symm_apply_apply φ, chshInequalities_lhs, chshInequalities_bound]
    have hb := chshExpr_detDist_bounds (chshDeltaHomEquiv 2 φ) (3 - (r.val : ZMod 4))
    split_ifs <;> linarith
  calc (P.weights.sum fun φ w ↦ w * (chshInequalities r).lhs (detDist φ))
      ≤ P.weights.sum fun _ w ↦ w * (chshInequalities r).bound :=
        Finset.sum_le_sum fun φ _ ↦ mul_le_mul_of_nonneg_left (hdet φ) (P.weights_nonneg φ)
    _ = (P.weights.sum fun _ w ↦ w) * (chshInequalities r).bound := by
        simp [Finsupp.sum, Finset.sum_mul]
    _ = (chshInequalities r).bound := by rw [P.total, one_mul]

/-- Every PR box `prBoxFamily r` is contextual. -/
theorem isContextual_prBoxFamily (r : Fin 8) : IsContextual (prBoxFamily r) := by
  rw [isContextual_iff]
  exact fun hnc ↦ prBoxFamily_violates_chshInequalities r
    (chshInequalities_holds_of_isNoncontextual hnc r)

/-- The canonical PR box `prBox` is contextual. -/
theorem isContextual_prBox : IsContextual prBox := by
  rw [← prBoxFamily_seven]; exact isContextual_prBoxFamily 7

private lemma exists_pair_sum_eq {L₀ U₀ L₁ U₁ d : ℝ} (h0 : L₀ ≤ U₀) (h1 : L₁ ≤ U₁)
    (hL : L₀ + L₁ ≤ d) (hU : d ≤ U₀ + U₁) :
    ∃ x₀ x₁ : ℝ, L₀ ≤ x₀ ∧ x₀ ≤ U₀ ∧ L₁ ≤ x₁ ∧ x₁ ≤ U₁ ∧ x₀ + x₁ = d := by
  refine ⟨max L₀ (d - U₁), d - max L₀ (d - U₁), le_max_left _ _, max_le h0 (by linarith), ?_,
    by have := le_max_right L₀ (d - U₁); linarith, by ring⟩
  rcases le_total L₀ (d - U₁) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

private lemma isNoncontextual_of_chshInequalities {p : sDist chshSSet (deltaZMod 2)}
    (hp : ∀ r : Fin 8, (chshInequalities r).Holds p) : IsNoncontextual p := by
  let u : ZMod 4 → ℝ := fun e ↦ p.prob (chshVertex e) (deltaZMod0 0)
  let c : ZMod 4 → ℝ := fun e ↦ p.prob (chshEdge e) (deltaZMod1 0 0)
  have hp01 : ∀ e, p.prob (chshEdge e) (deltaZMod1 0 1) = u e - c e := fun e ↦ by
    have h := chsh_prob_δ_one p e 0; rw [chshEdge_δ_one] at h; linarith
  have hp10 : ∀ e, p.prob (chshEdge e) (deltaZMod1 1 0) = u (e + 1) - c e := fun e ↦ by
    have h := chsh_prob_δ_zero p e 0; rw [chshEdge_δ_zero] at h; linarith
  have hp11 : ∀ e, p.prob (chshEdge e) (deltaZMod1 1 1) = 1 - u e - u (e + 1) + c e := fun e ↦ by
    have h := chsh_edge_prob_sum p e; have h1 := hp01 e; have h2 := hp10 e; linarith
  have hC : ∀ e, chshCorr p e = 1 - u e - u (e + 1) + 2 * c e := fun e ↦ by
    rw [chshCorr_def, hp11 e]; ring
  have hnn : ∀ e, 0 ≤ c e ∧ c e ≤ u e ∧ c e ≤ u (e + 1) ∧ u e + u (e + 1) - 1 ≤ c e := fun e ↦ by
    have h0 := p.prob_nonneg (chshEdge e) (deltaZMod1 0 0)
    have h1 := p.prob_nonneg (chshEdge e) (deltaZMod1 0 1)
    have h2 := p.prob_nonneg (chshEdge e) (deltaZMod1 1 0)
    have h3 := p.prob_nonneg (chshEdge e) (deltaZMod1 1 1)
    rw [hp01 e] at h1; rw [hp10 e] at h2; rw [hp11 e] at h3
    exact ⟨h0, by linarith, by linarith, by linarith⟩
  have hev_r : ∀ r : Fin 4, 0 ≤ chshExpr (3 - (r.val : ZMod 4)) p ∧
      chshExpr (3 - (r.val : ZMod 4)) p ≤ 2 := fun r ↦ by
    have hi := hp ⟨r.val, by omega⟩; have hj := hp ⟨r.val + 4, by omega⟩
    rw [BellInequality.holds_iff, chshInequalities_lhs, chshInequalities_bound] at hi hj
    have hmod : (3 - ((r.val + 4 : ℕ) : ZMod 4)) = 3 - (r.val : ZMod 4) := by
      push_cast; rw [show (4 : ZMod 4) = 0 by decide]; ring
    simp only [r.isLt, show ¬(r.val + 4 < 4) by omega, hmod, ↓reduceIte] at hi hj
    exact ⟨by linarith, by linarith⟩
  have hB0 : 0 ≤ chshExpr 0 p ∧ chshExpr 0 p ≤ 2 := by simpa using hev_r 3
  have hB1 : 0 ≤ chshExpr 1 p ∧ chshExpr 1 p ≤ 2 := by
    simpa [show (3 - 2 : ZMod 4) = 1 by decide] using hev_r 2
  have hB2 : 0 ≤ chshExpr 2 p ∧ chshExpr 2 p ≤ 2 := by
    simpa [show (3 - 1 : ZMod 4) = 2 by decide] using hev_r 1
  have hB3 : 0 ≤ chshExpr 3 p ∧ chshExpr 3 p ≤ 2 := by simpa using hev_r 0
  simp only [chshExpr_def, hC, zmod4_ne_01, zmod4_ne_02, zmod4_ne_03, zmod4_ne_12, zmod4_ne_13,
    zmod4_ne_23, zmod4_ne_01.symm, zmod4_ne_02.symm, zmod4_ne_03.symm, zmod4_ne_12.symm,
    zmod4_ne_13.symm, zmod4_ne_23.symm, ↓reduceIte, zero_add,
    show (1 : ZMod 4) + 1 = 2 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
    show (3 : ZMod 4) + 1 = 0 by decide] at hB0 hB1 hB2 hB3
  have hn0 := hnn 0; have hn1 := hnn 1; have hn2 := hnn 2; have hn3 := hnn 3
  rw [zero_add] at hn0; rw [show (1 : ZMod 4) + 1 = 2 by decide] at hn1
  rw [show (2 : ZMod 4) + 1 = 3 by decide] at hn2; rw [show (3 : ZMod 4) + 1 = 0 by decide] at hn3
  let L₀ := max 0 (c 0 + c 1 - u 1); let U₀ := min (c 0) (c 1)
  let L₁ := max 0 (u 0 + u 1 + u 2 - 1 - c 0 - c 1); let U₁ := min (u 0 - c 0) (u 2 - c 1)
  let L'₀ := max 0 (c 3 + c 2 - u 3); let U'₀ := min (c 3) (c 2)
  let L'₁ := max 0 (u 0 + u 3 + u 2 - 1 - c 3 - c 2); let U'₁ := min (u 0 - c 3) (u 2 - c 2)
  have hLU₀ : L₀ ≤ U₀ := by
    simp only [L₀, U₀, max_le_iff, le_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hLU₁ : L₁ ≤ U₁ := by
    simp only [L₁, U₁, max_le_iff, le_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hLU'₀ : L'₀ ≤ U'₀ := by
    simp only [L'₀, U'₀, max_le_iff, le_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hLU'₁ : L'₁ ≤ U'₁ := by
    simp only [L'₁, U'₁, max_le_iff, le_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hcross1 : L₀ + L₁ ≤ U'₀ + U'₁ := by
    dsimp only [L₀, L₁, U'₀, U'₁]
    rcases le_total 0 (c 0 + c 1 - u 1) with ha | ha <;>
      rcases le_total 0 (u 0 + u 1 + u 2 - 1 - c 0 - c 1) with hb | hb <;>
      rcases le_total (c 3) (c 2) with hc | hc <;>
      rcases le_total (u 0 - c 3) (u 2 - c 2) with hd | hd <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, ha, hb, hc, hd] <;> linarith
  have hcross2 : L'₀ + L'₁ ≤ U₀ + U₁ := by
    dsimp only [L'₀, L'₁, U₀, U₁]
    rcases le_total 0 (c 3 + c 2 - u 3) with ha | ha <;>
      rcases le_total 0 (u 0 + u 3 + u 2 - 1 - c 3 - c 2) with hb | hb <;>
      rcases le_total (c 0) (c 1) with hc | hc <;>
      rcases le_total (u 0 - c 0) (u 2 - c 1) with hd | hd <;>
      simp only [max_eq_left, max_eq_right, min_eq_left, min_eq_right, ha, hb, hc, hd] <;> linarith
  let d := max (L₀ + L₁) (L'₀ + L'₁)
  obtain ⟨x₀, x₁, hx₀L, hx₀U, hx₁L, hx₁U, hxsum⟩ := exists_pair_sum_eq hLU₀ hLU₁
    (le_max_left _ _) (max_le (add_le_add hLU₀ hLU₁) hcross2)
  obtain ⟨y₀, y₁, hy₀L, hy₀U, hy₁L, hy₁U, hysum⟩ := exists_pair_sum_eq hLU'₀ hLU'₁
    (le_max_right _ _) (max_le hcross1 (add_le_add hLU'₀ hLU'₁))
  simp only [L₀, U₀, L₁, U₁, max_le_iff, le_min_iff] at hx₀L hx₀U hx₁L hx₁U
  simp only [L'₀, U'₀, L'₁, U'₁, max_le_iff, le_min_iff] at hy₀L hy₀U hy₁L hy₁U
  let q : ZMod 2 → ZMod 2 → ℝ := fun a₀ a₂ ↦
    if a₀ = 0 then (if a₂ = 0 then d else u 0 - d)
    else (if a₂ = 0 then u 2 - d else 1 - u 0 - u 2 + d)
  let R₁ : ZMod 2 → ZMod 2 → ZMod 2 → ℝ := fun a₀ a₁ a₂ ↦
    if a₁ = 0 then
      if a₀ = 0 then (if a₂ = 0 then x₀ else c 0 - x₀)
      else (if a₂ = 0 then c 1 - x₀ else u 1 - c 0 - c 1 + x₀)
    else
      if a₀ = 0 then (if a₂ = 0 then x₁ else u 0 - c 0 - x₁)
      else (if a₂ = 0 then u 2 - c 1 - x₁ else 1 - u 0 - u 1 - u 2 + c 0 + c 1 + x₁)
  let R₃ : ZMod 2 → ZMod 2 → ZMod 2 → ℝ := fun a₀ a₂ a₃ ↦
    if a₃ = 0 then
      if a₀ = 0 then (if a₂ = 0 then y₀ else c 3 - y₀)
      else (if a₂ = 0 then c 2 - y₀ else u 3 - c 3 - c 2 + y₀)
    else
      if a₀ = 0 then (if a₂ = 0 then y₁ else u 0 - c 3 - y₁)
      else (if a₂ = 0 then u 2 - c 2 - y₁ else 1 - u 0 - u 3 - u 2 + c 3 + c 2 + y₁)
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hR₁_nn : ∀ a₀ a₁ a₂, 0 ≤ R₁ a₀ a₁ a₂ := fun a₀ a₁ a₂ ↦ by
    rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;> simp only [R₁, ↓reduceIte, h10] <;> linarith
  have hR₃_nn : ∀ a₀ a₂ a₃, 0 ≤ R₃ a₀ a₂ a₃ := fun a₀ a₂ a₃ ↦ by
    rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₃ with rfl | rfl <;> simp only [R₃, ↓reduceIte, h10] <;> linarith
  have hR₁_q : ∀ a₀ a₂, R₁ a₀ 0 a₂ + R₁ a₀ 1 a₂ = q a₀ a₂ := fun a₀ a₂ ↦ by
    rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      simp only [R₁, q, ↓reduceIte, h10] <;> linarith
  have hR₃_q : ∀ a₀ a₂, R₃ a₀ a₂ 0 + R₃ a₀ a₂ 1 = q a₀ a₂ := fun a₀ a₂ ↦ by
    rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      simp only [R₃, q, ↓reduceIte, h10] <;> linarith
  have hq_nn : ∀ a₀ a₂, 0 ≤ q a₀ a₂ := fun a₀ a₂ ↦ by
    rw [← hR₁_q]; exact add_nonneg (hR₁_nn a₀ 0 a₂) (hR₁_nn a₀ 1 a₂)
  let W : (ZMod 4 → ZMod 2) → ℝ := fun f ↦
    if q (f 0) (f 2) = 0 then 0 else R₁ (f 0) (f 1) (f 2) * R₃ (f 0) (f 2) (f 3) / q (f 0) (f 2)
  have hW_nn : ∀ f, 0 ≤ W f := fun f ↦ by
    dsimp only [W]; split_ifs
    · exact le_rfl
    · exact div_nonneg (mul_nonneg (hR₁_nn _ _ _) (hR₃_nn _ _ _)) (hq_nn _ _)
  let mk4 : ZMod 2 → ZMod 2 → ZMod 2 → ZMod 2 → (ZMod 4 → ZMod 2) := fun a₀ a₁ a₂ a₃ e ↦
    if e = 0 then a₀ else if e = 1 then a₁ else if e = 2 then a₂ else a₃
  have hmk4 : ∀ a₀ a₁ a₂ a₃, mk4 a₀ a₁ a₂ a₃ 0 = a₀ ∧ mk4 a₀ a₁ a₂ a₃ 1 = a₁ ∧
      mk4 a₀ a₁ a₂ a₃ 2 = a₂ ∧ mk4 a₀ a₁ a₂ a₃ 3 = a₃ := fun a₀ a₁ a₂ a₃ ↦ by
    simp [mk4, zmod4_ne_01.symm, zmod4_ne_02.symm, zmod4_ne_03.symm, zmod4_ne_12.symm,
      zmod4_ne_13.symm, zmod4_ne_23.symm]
  have hW_sum3 : ∀ a₀ a₁ a₂, W (mk4 a₀ a₁ a₂ 0) + W (mk4 a₀ a₁ a₂ 1) = R₁ a₀ a₁ a₂ :=
    fun a₀ a₁ a₂ ↦ by
      have he0 := hmk4 a₀ a₁ a₂ 0; have he1 := hmk4 a₀ a₁ a₂ 1
      dsimp only [W]
      rw [he0.1, he0.2.1, he0.2.2.1, he0.2.2.2, he1.1, he1.2.1, he1.2.2.1, he1.2.2.2]
      by_cases hq0 : q a₀ a₂ = 0
      · simp only [hq0, ↓reduceIte, add_zero]
        have := hR₁_q a₀ a₂; have := hR₁_nn a₀ 0 a₂; have := hR₁_nn a₀ 1 a₂
        rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;> linarith
      · simp only [hq0, ↓reduceIte]
        rw [← add_div, ← mul_add, hR₃_q, mul_div_cancel_right₀ _ hq0]
  have hW_sum1 : ∀ a₀ a₂ a₃, W (mk4 a₀ 0 a₂ a₃) + W (mk4 a₀ 1 a₂ a₃) = R₃ a₀ a₂ a₃ :=
    fun a₀ a₂ a₃ ↦ by
      have he0 := hmk4 a₀ 0 a₂ a₃; have he1 := hmk4 a₀ 1 a₂ a₃
      dsimp only [W]
      rw [he0.1, he0.2.1, he0.2.2.1, he0.2.2.2, he1.1, he1.2.1, he1.2.2.1, he1.2.2.2]
      by_cases hq0 : q a₀ a₂ = 0
      · simp only [hq0, ↓reduceIte, add_zero]
        have := hR₃_q a₀ a₂; have := hR₃_nn a₀ a₂ 0; have := hR₃_nn a₀ a₂ 1
        rcases zmod2_eq_zero_or_one a₃ with rfl | rfl <;> linarith
      · simp only [hq0, ↓reduceIte]
        rw [← add_div, ← add_mul, hR₁_q, mul_comm (q a₀ a₂), mul_div_cancel_right₀ _ hq0]
  have hsum4 : ∀ G : (ZMod 4 → ZMod 2) → ℝ, ∑ f : ZMod 4 → ZMod 2, G f =
      ∑ a₀ : ZMod 2, ∑ a₁ : ZMod 2, ∑ a₂ : ZMod 2, ∑ a₃ : ZMod 2, G (mk4 a₀ a₁ a₂ a₃) := fun G ↦ by
    let e4 : ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)) ≃ (ZMod 4 → ZMod 2) :=
      { toFun := fun ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩ ↦ mk4 a₀ a₁ a₂ a₃
        invFun := fun f ↦ ⟨⟨f 0, f 1⟩, ⟨f 2, f 3⟩⟩
        left_inv := fun ⟨⟨a₀, a₁⟩, ⟨a₂, a₃⟩⟩ ↦ by
          have h := hmk4 a₀ a₁ a₂ a₃; simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
        right_inv := fun f ↦ funext fun e ↦ by
          rcases zmod4_cases e with rfl | rfl | rfl | rfl <;>
            simp [mk4, zmod4_ne_01.symm, zmod4_ne_02.symm, zmod4_ne_03.symm, zmod4_ne_12.symm,
              zmod4_ne_13.symm, zmod4_ne_23.symm] }
    rw [← Equiv.sum_comp e4 G]; simp only [Fintype.sum_prod_type, e4, Equiv.coe_fn_mk]
  have hsum_z2 : ∀ h : ZMod 2 → ℝ, ∑ a : ZMod 2, h a = h 0 + h 1 := fun h ↦ by
    have : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
      ext a; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact zmod2_eq_zero_or_one a
    rw [this, Finset.sum_pair]
    exact by decide
  have hR₁_0 : ∀ a₀ a₁, R₁ a₀ a₁ 0 + R₁ a₀ a₁ 1 = p.prob (chshEdge 0) (deltaZMod1 a₀ a₁) := by
    intro a₀ a₁; rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      simp only [R₁, hp01 0, hp10 0, hp11 0, zero_add, ↓reduceIte, h10] <;> linarith
  have hR₁_1 : ∀ a₁ a₂, R₁ 0 a₁ a₂ + R₁ 1 a₁ a₂ = p.prob (chshEdge 1) (deltaZMod1 a₁ a₂) := by
    intro a₁ a₂; rcases zmod2_eq_zero_or_one a₁ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      simp only [R₁, hp01 1, hp10 1, hp11 1, show (1 : ZMod 4) + 1 = 2 by decide, ↓reduceIte,
        h10] <;> linarith
  have hR₃_2 : ∀ a₂ a₃, R₃ 0 a₂ a₃ + R₃ 1 a₂ a₃ = p.prob (chshEdge 2) (deltaZMod1 a₂ a₃) := by
    intro a₂ a₃; rcases zmod2_eq_zero_or_one a₂ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₃ with rfl | rfl <;>
      simp only [R₃, hp01 2, hp10 2, hp11 2, show (2 : ZMod 4) + 1 = 3 by decide, ↓reduceIte,
        h10] <;> linarith
  have hR₃_3 : ∀ a₃ a₀, R₃ a₀ 0 a₃ + R₃ a₀ 1 a₃ = p.prob (chshEdge 3) (deltaZMod1 a₃ a₀) := by
    intro a₃ a₀; rcases zmod2_eq_zero_or_one a₃ with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one a₀ with rfl | rfl <;>
      simp only [R₃, hp01 3, hp10 3, hp11 3, show (3 : ZMod 4) + 1 = 0 by decide, ↓reduceIte,
        h10] <;> linarith
  let Q : Convexity.StdSimplex ℝ (ZMod 4 → ZMod 2) :=
    { weights := Finsupp.onFinset Finset.univ W (fun _ _ ↦ Finset.mem_univ _)
      nonneg := hW_nn
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        change ∑ f : ZMod 4 → ZMod 2, W f = 1
        rw [hsum4 W]; simp only [hsum_z2, hW_sum3, hR₁_0]
        have := chsh_edge_prob_sum p 0; linarith }
  rw [isNoncontextual_iff]
  refine ⟨Q.map (chshDeltaHomEquiv 2).symm, sDist_chsh_ext_edge fun e ↦ ?_⟩
  ext y
  rw [deltaZMod1_eta y, thetaMap_app, Convexity.StdSimplex.map_map,
    Convexity.StdSimplex.weights_map_apply, Finset.sum_filter]
  have hcond : ∀ f : ZMod 4 → ZMod 2,
      (((chshDeltaHomEquiv 2).symm f).app (op ⦋1⦌) (chshEdge e) = deltaZMod1 (y 0) (y 1)) ↔
        (f e = y 0 ∧ f (e + 1) = y 1) := fun f ↦ by
    rw [chshDeltaHomEquiv_symm_app_edge, deltaZMod1_eq_iff]
  rw [← sDist.prob_def]
  dsimp only [Q]
  simp only [Finsupp.onFinset_apply, hcond]
  rw [hsum4]
  have hmk4_0 : ∀ a₀ a₁ a₂ a₃, mk4 a₀ a₁ a₂ a₃ 0 = a₀ := fun _ _ _ _ ↦ (hmk4 _ _ _ _).1
  have hmk4_1 : ∀ a₀ a₁ a₂ a₃, mk4 a₀ a₁ a₂ a₃ 1 = a₁ := fun _ _ _ _ ↦ (hmk4 _ _ _ _).2.1
  have hmk4_2 : ∀ a₀ a₁ a₂ a₃, mk4 a₀ a₁ a₂ a₃ 2 = a₂ := fun _ _ _ _ ↦ (hmk4 _ _ _ _).2.2.1
  have hmk4_3 : ∀ a₀ a₁ a₂ a₃, mk4 a₀ a₁ a₂ a₃ 3 = a₃ := fun _ _ _ _ ↦ (hmk4 _ _ _ _).2.2.2
  rcases zmod4_cases e with rfl | rfl | rfl | rfl
  · rw [zero_add]
    simp only [hmk4_0, hmk4_1, hsum_z2]
    rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
      rcases zmod2_eq_zero_or_one (y 1) with hy1 | hy1 <;>
      (simp only [hy0, hy1, h10, h10.symm, and_self, and_true, and_false, ↓reduceIte,
        add_zero, zero_add]
       have hs0 := hW_sum3 (y 0) (y 1) 0; have hs1 := hW_sum3 (y 0) (y 1) 1
       have hr := hR₁_0 (y 0) (y 1); rw [hy0, hy1] at hs0 hs1 hr; linarith)
  · rw [show (1 : ZMod 4) + 1 = 2 by decide]
    simp only [hmk4_1, hmk4_2, hsum_z2]
    rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
      rcases zmod2_eq_zero_or_one (y 1) with hy1 | hy1 <;>
      (simp only [hy0, hy1, h10, h10.symm, and_self, and_true, and_false, ↓reduceIte,
        add_zero, zero_add]
       have hs0 := hW_sum3 0 (y 0) (y 1); have hs1 := hW_sum3 1 (y 0) (y 1)
       have hr := hR₁_1 (y 0) (y 1); rw [hy0, hy1] at hs0 hs1 hr; linarith)
  · rw [show (2 : ZMod 4) + 1 = 3 by decide]
    simp only [hmk4_2, hmk4_3, hsum_z2]
    rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
      rcases zmod2_eq_zero_or_one (y 1) with hy1 | hy1 <;>
      (simp only [hy0, hy1, h10, h10.symm, and_self, and_true, and_false, ↓reduceIte,
        add_zero, zero_add]
       have hs0 := hW_sum1 0 (y 0) (y 1); have hs1 := hW_sum1 1 (y 0) (y 1)
       have hr := hR₃_2 (y 0) (y 1); rw [hy0, hy1] at hs0 hs1 hr; linarith)
  · rw [show (3 : ZMod 4) + 1 = 0 by decide]
    simp only [hmk4_3, hmk4_0, hsum_z2]
    rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
      rcases zmod2_eq_zero_or_one (y 1) with hy1 | hy1 <;>
      (simp only [hy0, hy1, h10, h10.symm, and_self, and_true, and_false, ↓reduceIte,
        add_zero, zero_add]
       have hs0 := hW_sum1 (y 1) 0 (y 0); have hs1 := hW_sum1 (y 1) 1 (y 0)
       have hr := hR₃_3 (y 0) (y 1); rw [hy0, hy1] at hs0 hs1 hr; linarith)

/-- Fine's characterization (`eq:CHSHineq`): a simplicial distribution on the CHSH scenario is
noncontextual if and only if it satisfies all eight CHSH Bell inequalities. -/
theorem isNoncontextual_chsh_iff (p : sDist chshSSet (deltaZMod 2)) :
    IsNoncontextual p ↔ ∀ r : Fin 8, (chshInequalities r).Holds p :=
  ⟨chshInequalities_holds_of_isNoncontextual, isNoncontextual_of_chshInequalities⟩

/-- Each of the eight CHSH inequalities `chshInequalities r` is a Bell inequality on the CHSH
scenario $(X, \Delta_{\mathbb{Z}_2})$. -/
theorem isBellInequality_chshInequalities (r : Fin 8) :
    IsBellInequality (chshInequalities r) := by
  rw [isBellInequality_def]
  refine ⟨fun _ hp ↦ chshInequalities_holds_of_isNoncontextual hp r, ?_,
    ⟨prBoxFamily r, isContextual_prBoxFamily r, prBoxFamily_violates_chshInequalities r⟩⟩
  by_cases hlt : r.val < 4
  · refine ⟨detDist ((chshDeltaHomEquiv 2).symm fun _ ↦ 0), isNoncontextual_detDist _, ?_⟩
    rw [BellInequality.saturated_iff, chshInequalities_lhs, chshInequalities_bound]
    simp only [hlt, ↓reduceIte]
    rw [chshExpr_def, chshCorr_detDist, chshCorr_detDist, chshCorr_detDist, chshCorr_detDist]
    simp only [↓reduceIte]
    rcases zmod4_cases (3 - (r.val : ZMod 4)) with h | h | h | h <;> rw [h] <;>
      simp [zmod4_ne_01, zmod4_ne_02, zmod4_ne_03, zmod4_ne_12, zmod4_ne_13, zmod4_ne_23,
        zmod4_ne_01.symm, zmod4_ne_02.symm, zmod4_ne_03.symm, zmod4_ne_12.symm, zmod4_ne_13.symm,
        zmod4_ne_23.symm] <;> norm_num
  · let k : ZMod 4 := 3 - (r.val : ZMod 4)
    let f : ZMod 4 → ZMod 2 := fun e ↦ if e = k + 2 then 1 else 0
    refine ⟨detDist ((chshDeltaHomEquiv 2).symm f), isNoncontextual_detDist _, ?_⟩
    rw [BellInequality.saturated_iff, chshInequalities_lhs, chshInequalities_bound]
    simp only [hlt, ↓reduceIte]
    rw [chshExpr_def, chshCorr_detDist, chshCorr_detDist, chshCorr_detDist, chshCorr_detDist]
    have hf : ∀ e, f e = if e = k + 2 then 1 else 0 := fun _ ↦ rfl
    have hk_def : 3 - (r.val : ZMod 4) = k := rfl
    rw [hk_def]
    simp only [hf, zero_add, show (1 : ZMod 4) + 1 = 2 by decide,
      show (2 : ZMod 4) + 1 = 3 by decide, show (3 : ZMod 4) + 1 = 0 by decide]
    rcases zmod4_cases k with hk | hk | hk | hk <;> rw [hk] <;>
      simp [show (0 : ZMod 4) + 2 = 2 by decide, show (1 : ZMod 4) + 2 = 3 by decide,
        show (2 : ZMod 4) + 2 = 0 by decide, show (3 : ZMod 4) + 2 = 1 by decide,
        zmod4_ne_01, zmod4_ne_02, zmod4_ne_03, zmod4_ne_12, zmod4_ne_13, zmod4_ne_23,
        zmod4_ne_01.symm, zmod4_ne_02.symm, zmod4_ne_03.symm, zmod4_ne_12.symm, zmod4_ne_13.symm,
        zmod4_ne_23.symm]

/-- The eight CHSH inequalities form the complete Bell inequality system for the CHSH
scenario $(X, \Delta_{\mathbb{Z}_2})$ (`eq:CHSHineq`). -/
theorem isBellInequalitySystem_chsh : IsBellInequalitySystem chshInequalities :=
  (isBellInequalitySystem_iff chshInequalities).2
    ⟨isBellInequality_chshInequalities, isNoncontextual_chsh_iff⟩

end Papers.arxiv_2412_10963
