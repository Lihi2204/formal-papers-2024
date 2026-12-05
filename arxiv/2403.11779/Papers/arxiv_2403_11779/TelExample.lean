module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerard Memmi, "Home Spaces and Invariants
   to Analyze Parameterized Petri Nets", arXiv:2403.11779, https://arxiv.org/abs/2403.11779.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11779.Decomposition
public import Papers.arxiv_2403_11779.Defs

import Mathlib.Tactic.Ring
import Papers.arxiv_2403_11779.HomeSpaces

/-!
# Section 6.2 (Part 1): Parameterized Telecommunication Petri Net `TEL(x,y)`

This module formalizes the parameterized Petri net `TEL(x,y)` from Section 6.2 of Gerard Memmi,
*"Home Spaces and Invariants to Analyze Parameterized Petri Nets"* (`arXiv:2403.11779`,
`main.tex:891-1016`, Figures `\label{Mame}` and
`\label{fig: tableau-parameterrized}`).

## Main definitions

- `TelPlace`, `TelTrans`, `telNet`, `telInit`, `telF₁`, `telF₂`, `telF₃`, `telGB₁`,
  `telHS₀`, `telHS₁`, `telHS₂`, `telHS₃`.

## Main results

- `telGB₁_isGeneratingSet_nat`, `telNet_isMinimalSemiflow_iff`, `telGB₁_minimalSupports`.
- Home-space refinement chain (`HS₀ → HS₁ → HS₂ → HS₃ → {q₀}`): `telHS₀_refines_telHS₁`,
  `telHS₁_refines_telHS₂`, `telHS₂_refines_telHS₃`, `telHS₃_reaches_init`,
  `telNet_init_isHomeState`, `telNet_isLive`, `telNet_propP1`.
- Extremums via Theorem 4: `telNet_mu_CLA`, `telNet_CLA_le_min`,
  `telNet_mu_CA`, `telNet_CA_le_x`, reachability of `CA = x` (`telNet_CA_eq_x_reachable`),
  and failure of `𝒫₂(x,y)` when `x > y > 0` (`telNet_not_propP2_of_gt`).
-/

public section

namespace Papers.arxiv_2403_11779

/-! ### Reusable Iteration Lemmas for Parameterized Petri Net Executions -/

section IterHelpers

/-- Iterating a macro-transition `δin ⟶* δout` `n` times by monotonicity. -/
theorem canReach_iter_delta {P T : Type} (pn : PetriNet P T) (δin δout : P → ℕ)
    (h1 : pn.toLTS.CanReach δin δout) :
    ∀ n : ℕ, pn.toLTS.CanReach (n • δin) (n • δout)
  | 0 => by
    have h0 : (0 : ℕ) • δin = (0 : ℕ) • δout := by funext p; simp
    rw [h0]
    exact Cslib.LTS.CanReach.refl pn.toLTS _
  | n + 1 => by
    have hstep : pn.toLTS.CanReach (δin + n • δin) (δout + n • δin) :=
      PetriNet.toLTS_canReach_add h1
    have hrest : pn.toLTS.CanReach (n • δin + δout) (n • δout + δout) :=
      PetriNet.toLTS_canReach_add (canReach_iter_delta pn δin δout h1 n)
    have heq1 : (n + 1) • δin = δin + n • δin := by
      funext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have heq2 : δout + n • δin = n • δin + δout := add_comm _ _
    have heq3 : n • δout + δout = (n + 1) • δout := by
      funext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [heq1, ← heq3]
    exact canReach_trans hstep (heq2 ▸ hrest)

/-- Iterating a catalyst-preserving macro-transition `c + δin ⟶* c + δout` `n` times. -/
theorem canReach_iter_catalyst {P T : Type} (pn : PetriNet P T) (c δin δout : P → ℕ)
    (h1 : pn.toLTS.CanReach (c + δin) (c + δout)) :
    ∀ n : ℕ, pn.toLTS.CanReach (c + n • δin) (c + n • δout)
  | 0 => by
    have h0 : c + (0 : ℕ) • δin = c + (0 : ℕ) • δout := by funext p; simp
    rw [h0]
    exact Cslib.LTS.CanReach.refl pn.toLTS _
  | n + 1 => by
    have hstep : pn.toLTS.CanReach ((c + δin) + n • δin) ((c + δout) + n • δin) :=
      PetriNet.toLTS_canReach_add h1
    have hrest : pn.toLTS.CanReach ((c + n • δin) + δout) ((c + n • δout) + δout) :=
      PetriNet.toLTS_canReach_add (canReach_iter_catalyst pn c δin δout h1 n)
    have heq1 : c + (n + 1) • δin = (c + δin) + n • δin := by
      funext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have heq2 : (c + δout) + n • δin = (c + n • δin) + δout := by
      funext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have heq3 : (c + n • δout) + δout = c + (n + 1) • δout := by
      funext p; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    rw [heq1, ← heq3]
    exact canReach_trans hstep (heq2 ▸ hrest)

/-- Firing a single transition `t` directly transforms `Pre(·, t)` into `Post(·, t)`. -/
theorem canReach_of_single_fire {P T : Type} (pn : PetriNet P T) (t : T) :
    pn.toLTS.CanReach (fun p => pn.pre p t) (fun p => pn.post p t) := by
  apply canReach_of_tr
  rw [pn.toLTS_tr_iff, pn.isEnabled_iff]
  exact ⟨fun _ => le_rfl, fun _ => Nat.add_comm _ _⟩

/-- Positive semiflow invariants are preserved along any reachability path. -/
theorem dotProduct_eq_of_canReach {P T : Type} [Fintype P] {pn : PetriNet P T}
    {f q₁ q₂ : P → ℕ} (hf : pn.IsPosSemiflow f) (hr : pn.toLTS.CanReach q₁ q₂) :
    dotProduct f q₂ = dotProduct f q₁ :=
  hf.dotProduct_eq (mem_reachabilitySet_singleton_iff.mpr hr)

end IterHelpers

/-! ### The Parameterized Petri Net `TEL(x,y)` (`main.tex:893-1016`) -/

section TEL

/-- Places of `TEL(x,y)` (`main.tex:895`):
`P_TEL = {LA, CLA, WLA, A, CA, PU, S, F, R}`. -/
inductive TelPlace : Type
  | LA
  | CLA
  | WLA
  | A
  | CA
  | PU
  | S
  | F
  | R
  deriving DecidableEq

/-- `Fintype` instance for `TelPlace`. -/
instance instFintypeTelPlace : Fintype TelPlace where
  elems := {.LA, .CLA, .WLA, .A, .CA, .PU, .S, .F, .R}
  complete p := by cases p <;> simp

/-- Transitions of `TEL(x,y)` and `TEL2(x,y)` (`main.tex:897`):
`T_TEL = {t₁, ..., t₉}`. -/
inductive TelTrans : Type
  | t₁
  | t₂
  | t₃
  | t₄
  | t₅
  | t₆
  | t₇
  | t₈
  | t₉
  deriving DecidableEq

/-- `Fintype` instance for `TelTrans`. -/
instance instFintypeTelTrans : Fintype TelTrans where
  elems := {.t₁, .t₂, .t₃, .t₄, .t₅, .t₆, .t₇, .t₈, .t₉}
  complete t := by cases t <;> simp

private def telUnit (p₀ : TelPlace) : TelPlace → ℕ :=
  fun p => if p = p₀ then 1 else 0

/-- The Petri net `TEL(x,y)` (`main.tex:893-938`, Figure `\label{Mame}`):
- `t₁: LA → PU`, `t₂: S → CLA`, `t₃: CLA + F → LA + R`, `t₄: CLA → WLA + R`,
- `t₅: S → WLA + R`, `t₆: WLA + F → LA`, `t₇: A + PU → S + CA`,
- `t₈: CA → F`, `t₉: R → A`. -/
def telNet : PetriNet TelPlace TelTrans where
  pre p t :=
    match t, p with
    | .t₁, .LA => 1
    | .t₂, .S => 1
    | .t₃, .CLA => 1
    | .t₃, .F => 1
    | .t₄, .CLA => 1
    | .t₅, .S => 1
    | .t₆, .WLA => 1
    | .t₆, .F => 1
    | .t₇, .A => 1
    | .t₇, .PU => 1
    | .t₈, .CA => 1
    | .t₉, .R => 1
    | _, _ => 0
  post p t :=
    match t, p with
    | .t₁, .PU => 1
    | .t₂, .CLA => 1
    | .t₃, .LA => 1
    | .t₃, .R => 1
    | .t₄, .WLA => 1
    | .t₄, .R => 1
    | .t₅, .WLA => 1
    | .t₅, .R => 1
    | .t₆, .LA => 1
    | .t₇, .S => 1
    | .t₇, .CA => 1
    | .t₈, .F => 1
    | .t₉, .A => 1
    | _, _ => 0

/-- Parameterized initial marking `q₀` of `TEL(x,y)` (`main.tex:924,943`):
`q₀(LA) = x`, `q₀(A) = y`, and `0` elsewhere. -/
def telInit (x y : ℕ) : TelPlace → ℕ
  | .LA => x
  | .A => y
  | _ => 0

/-- Minimal semiflow `f₁` of `TEL(x,y)` (`main.tex:930`):
support `{LA, CLA, WLA, PU, S}`. -/
def telF₁ : TelPlace → ℕ
  | .LA | .CLA | .WLA | .PU | .S => 1
  | _ => 0

/-- Minimal semiflow `f₂` of `TEL(x,y)` (`main.tex:932`):
support `{LA, PU, F, CA}`. -/
def telF₂ : TelPlace → ℕ
  | .LA | .PU | .F | .CA => 1
  | _ => 0

/-- Minimal semiflow `f₃` of `TEL(x,y)` (`main.tex:934`):
support `{CLA, S, R, A}`. -/
def telF₃ : TelPlace → ℕ
  | .CLA | .S | .R | .A => 1
  | _ => 0

/-- The generating set `𝒢ℬ₁ = {f₁, f₂, f₃}` of `TEL(x,y)` (`main.tex:928`). -/
def telGB₁ : Finset (TelPlace → ℕ) :=
  {telF₁, telF₂, telF₃}

private theorem telPlace_sum (f : TelPlace → ℕ) :
    ∑ p : TelPlace, f p =
      f .LA + f .CLA + f .WLA + f .A + f .CA + f .PU + f .S + f .F + f .R := by
  have huniv : (Finset.univ : Finset TelPlace) =
      {.LA, .CLA, .WLA, .A, .CA, .PU, .S, .F, .R} := by
    ext p; cases p <;> simp
  rw [huniv]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true]
  ring

/-- Evaluation of `f₁ᵀ q` on `TEL(x,y)`. -/
theorem telF₁_dotProduct (q : TelPlace → ℕ) :
    dotProduct telF₁ q = q .LA + q .CLA + q .WLA + q .PU + q .S := by
  simp only [dotProduct, telPlace_sum, telF₁, one_mul, zero_mul]
  omega

/-- Evaluation of `f₂ᵀ q` on `TEL(x,y)`. -/
theorem telF₂_dotProduct (q : TelPlace → ℕ) :
    dotProduct telF₂ q = q .LA + q .PU + q .F + q .CA := by
  simp only [dotProduct, telPlace_sum, telF₂, one_mul, zero_mul]
  omega

/-- Evaluation of `f₃ᵀ q` on `TEL(x,y)`. -/
theorem telF₃_dotProduct (q : TelPlace → ℕ) :
    dotProduct telF₃ q = q .CLA + q .S + q .R + q .A := by
  simp only [dotProduct, telPlace_sum, telF₃, one_mul, zero_mul]
  omega

/-- Exact characterization of `ℱ⁺(TEL)`: every positive semiflow is uniquely an `ℕ`-linear
combination `f(WLA) • f₁ + f(F) • f₂ + f(R) • f₃`. -/
theorem telNet_isPosSemiflow_iff (f : TelPlace → ℕ) :
    telNet.IsPosSemiflow f ↔
      f = f .WLA • telF₁ + f .F • telF₂ + f .R • telF₃ := by
  rw [telNet.isPosSemiflow_iff]
  constructor
  · intro hf
    have h1 := hf .t₁
    have h2 := hf .t₂
    have h4 := hf .t₄
    have h6 := hf .t₆
    have h8 := hf .t₈
    have h9 := hf .t₉
    simp only [dotProduct, telPlace_sum, telNet, mul_zero, mul_one, add_zero, zero_add]
      at h1 h2 h4 h6 h8 h9
    funext p
    cases p <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, telF₁, telF₂, telF₃] <;> omega
  · intro heq t
    rw [heq]
    cases t <;>
      simp only [dotProduct, telPlace_sum, telNet, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        telF₁, telF₂, telF₃] <;> omega

/-- `f₁` is a positive semiflow of `TEL(x,y)`. -/
theorem telF₁_isPosSemiflow : telNet.IsPosSemiflow telF₁ := by
  rw [telNet_isPosSemiflow_iff]; funext p; cases p <;> simp [telF₁]

/-- `f₂` is a positive semiflow of `TEL(x,y)`. -/
theorem telF₂_isPosSemiflow : telNet.IsPosSemiflow telF₂ := by
  rw [telNet_isPosSemiflow_iff]; funext p; cases p <;> simp [telF₂]

/-- `f₃` is a positive semiflow of `TEL(x,y)`. -/
theorem telF₃_isPosSemiflow : telNet.IsPosSemiflow telF₃ := by
  rw [telNet_isPosSemiflow_iff]; funext p; cases p <;> simp [telF₃]

/-- `𝒢ℬ₁ = {f₁, f₂, f₃}` is a generating set of `ℱ⁺(TEL)` over `ℕ` (and hence over `ℚ≥0`
and `ℚ`, `main.tex:928,944`). -/
theorem telGB₁_isGeneratingSet_nat :
    telNet.IsGeneratingSetOver ℕ (telGB₁ : Set (TelPlace → ℕ)) := by
  rw [telNet.isGeneratingSetOver_iff]
  refine ⟨?_, fun f hf => ?_⟩
  · intro g hg
    simp only [telGB₁, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl | rfl
    · exact telF₁_isPosSemiflow
    · exact telF₂_isPosSemiflow
    · exact telF₃_isPosSemiflow
  · have hdecomp := (telNet_isPosSemiflow_iff f).mp hf
    have h12 : telF₁ ≠ telF₂ := fun h => by
      have := congrFun h .WLA; simp [telF₁, telF₂] at this
    have h13 : telF₁ ≠ telF₃ := fun h => by
      have := congrFun h .WLA; simp [telF₁, telF₃] at this
    have h23 : telF₂ ≠ telF₃ := fun h => by
      have := congrFun h .F; simp [telF₂, telF₃] at this
    refine ⟨telGB₁, fun g =>
      if g = telF₁ then f .WLA else if g = telF₂ then f .F else f .R,
      Set.Subset.rfl, fun p => ?_⟩
    simp only [Nat.cast_id, telGB₁]
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    have hp := congrFun hdecomp p
    simp only [↓reduceIte, h12.symm, h13.symm, h23.symm, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hp ⊢
    omega

/-- `TEL(x,y)` has exactly three minimal semiflows: `f₁`, `f₂`, `f₃` (`main.tex:928`). -/
theorem telNet_isMinimalSemiflow_iff (f : TelPlace → ℕ) :
    telNet.IsMinimalSemiflow f ↔ f ∈ telGB₁ := by
  constructor
  · intro hmin
    have hmem := (isMinimalSemiflow_iff_mem_every_nat_generatingSet telNet f).mp hmin
      (telGB₁ : Set (TelPlace → ℕ)) telGB₁_isGeneratingSet_nat
    exact Finset.mem_coe.mp hmem
  · intro hmem
    simp only [telGB₁, Finset.mem_insert, Finset.mem_singleton] at hmem
    rw [telNet.isMinimalSemiflow_iff]
    rcases hmem with rfl | rfl | rfl
    · refine ⟨telF₁_isPosSemiflow, fun h => by simpa [telF₁] using congrFun h .WLA,
        fun g hg hg0 hle => ?_⟩
      have hdecomp := (telNet_isPosSemiflow_iff g).mp hg
      have hF0 : g .F = 0 := Nat.eq_zero_of_le_zero (hle .F)
      have hR0 : g .R = 0 := Nat.eq_zero_of_le_zero (hle .R)
      have hW_le : g .WLA ≤ 1 := hle .WLA
      have hW_ne0 : g .WLA ≠ 0 := by
        intro h0; apply hg0; rw [hdecomp, h0, hF0, hR0]; simp
      have hW1 : g .WLA = 1 := by omega
      rw [hdecomp, hW1, hF0, hR0]; simp
    · refine ⟨telF₂_isPosSemiflow, fun h => by simpa [telF₂] using congrFun h .F,
        fun g hg hg0 hle => ?_⟩
      have hdecomp := (telNet_isPosSemiflow_iff g).mp hg
      have hW0 : g .WLA = 0 := Nat.eq_zero_of_le_zero (hle .WLA)
      have hR0 : g .R = 0 := Nat.eq_zero_of_le_zero (hle .R)
      have hF_le : g .F ≤ 1 := hle .F
      have hF_ne0 : g .F ≠ 0 := by
        intro h0; apply hg0; rw [hdecomp, hW0, h0, hR0]; simp
      have hF1 : g .F = 1 := by omega
      rw [hdecomp, hW0, hF1, hR0]; simp
    · refine ⟨telF₃_isPosSemiflow, fun h => by simpa [telF₃] using congrFun h .R,
        fun g hg hg0 hle => ?_⟩
      have hdecomp := (telNet_isPosSemiflow_iff g).mp hg
      have hW0 : g .WLA = 0 := Nat.eq_zero_of_le_zero (hle .WLA)
      have hF0 : g .F = 0 := Nat.eq_zero_of_le_zero (hle .F)
      have hR_le : g .R ≤ 1 := hle .R
      have hR_ne0 : g .R ≠ 0 := by
        intro h0; apply hg0; rw [hdecomp, hW0, hF0, h0]; simp
      have hR1 : g .R = 1 := by omega
      rw [hdecomp, hW0, hF0, hR1]; simp

/-- Each of `f₁`, `f₂`, `f₃` has minimal support in `TEL(x,y)` (`main.tex:928`). -/
theorem telGB₁_minimalSupports :
    telNet.IsMinimalSupport (Function.support telF₁) ∧
      telNet.IsMinimalSupport (Function.support telF₂) ∧
      telNet.IsMinimalSupport (Function.support telF₃) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [telNet.isMinimalSupport_iff]
    refine ⟨⟨telF₁, telF₁_isPosSemiflow, rfl⟩, ⟨.WLA, by simp [telF₁]⟩, fun g hg hg0 hss => ?_⟩
    have hdecomp := (telNet_isPosSemiflow_iff g).mp hg
    have hF0 : g .F = 0 := by
      by_contra h
      have : TelPlace.F ∈ Function.support telF₁ := hss.subset h
      simp [telF₁] at this
    have hR0 : g .R = 0 := by
      by_contra h
      have : TelPlace.R ∈ Function.support telF₁ := hss.subset h
      simp [telF₁] at this
    have hW_ne0 : g .WLA ≠ 0 := by
      intro h0; apply hg0; rw [hdecomp, h0, hF0, hR0]; simp
    have hsupp : Function.support g = Function.support telF₁ := by
      rw [hdecomp, hF0, hR0, zero_smul, zero_smul, add_zero, add_zero,
        support_smul_nat_eq hW_ne0]
    exact hss.ne hsupp
  · rw [telNet.isMinimalSupport_iff]
    refine ⟨⟨telF₂, telF₂_isPosSemiflow, rfl⟩, ⟨.F, by simp [telF₂]⟩, fun g hg hg0 hss => ?_⟩
    have hdecomp := (telNet_isPosSemiflow_iff g).mp hg
    have hW0 : g .WLA = 0 := by
      by_contra h
      have : TelPlace.WLA ∈ Function.support telF₂ := hss.subset h
      simp [telF₂] at this
    have hR0 : g .R = 0 := by
      by_contra h
      have : TelPlace.R ∈ Function.support telF₂ := hss.subset h
      simp [telF₂] at this
    have hF_ne0 : g .F ≠ 0 := by
      intro h0; apply hg0; rw [hdecomp, hW0, h0, hR0]; simp
    have hsupp : Function.support g = Function.support telF₂ := by
      rw [hdecomp, hW0, hR0, zero_smul, zero_smul, zero_add, add_zero,
        support_smul_nat_eq hF_ne0]
    exact hss.ne hsupp
  · rw [telNet.isMinimalSupport_iff]
    refine ⟨⟨telF₃, telF₃_isPosSemiflow, rfl⟩, ⟨.R, by simp [telF₃]⟩, fun g hg hg0 hss => ?_⟩
    have hdecomp := (telNet_isPosSemiflow_iff g).mp hg
    have hW0 : g .WLA = 0 := by
      by_contra h
      have : TelPlace.WLA ∈ Function.support telF₃ := hss.subset h
      simp [telF₃] at this
    have hF0 : g .F = 0 := by
      by_contra h
      have : TelPlace.F ∈ Function.support telF₃ := hss.subset h
      simp [telF₃] at this
    have hR_ne0 : g .R ≠ 0 := by
      intro h0; apply hg0; rw [hdecomp, hW0, hF0, h0]; simp
    have hsupp : Function.support g = Function.support telF₃ := by
      rw [hdecomp, hW0, hF0, zero_smul, zero_smul, add_zero, zero_add,
        support_smul_nat_eq hR_ne0]
    exact hss.ne hsupp

/-- The three semiflow invariants of `TEL(x,y)` (`main.tex:946-950`):
`f₁ᵀ q = x`, `f₂ᵀ q = x`, `f₃ᵀ q = y` for every reachable marking `q`. -/
theorem telNet_invariants (x y : ℕ) {q : TelPlace → ℕ}
    (hq : q ∈ ReachabilitySet telNet.toLTS {telInit x y}) :
    dotProduct telF₁ q = x ∧ dotProduct telF₂ q = x ∧ dotProduct telF₃ q = y := by
  have h1 := telF₁_isPosSemiflow.dotProduct_eq hq
  have h2 := telF₂_isPosSemiflow.dotProduct_eq hq
  have h3 := telF₃_isPosSemiflow.dotProduct_eq hq
  simp only [telF₁_dotProduct, telF₂_dotProduct, telF₃_dotProduct, telInit] at h1 h2 h3
  exact ⟨by simpa [telF₁_dotProduct] using h1,
    by simpa [telF₂_dotProduct] using h2,
    by simpa [telF₃_dotProduct] using h3⟩

/-- Initial home space `HS₀` of `TEL(x,y)` (`main.tex:969-970`). -/
def telHS₀ (x y : ℕ) : Set (TelPlace → ℕ) :=
  { q | dotProduct telF₁ q = x ∧ dotProduct telF₂ q = x ∧ dotProduct telF₃ q = y }

/-- First refined home space `HS₁ = { q ∈ HS₀ | q(S) = q(CLA) = q(R) = 0 }` (`main.tex:975`). -/
def telHS₁ (x y : ℕ) : Set (TelPlace → ℕ) :=
  { q ∈ telHS₀ x y | q .S = 0 ∧ q .CLA = 0 ∧ q .R = 0 }

/-- Second refined home space `HS₂ = { q ∈ HS₁ | q(CA) = 0 }` (`main.tex:978`). -/
def telHS₂ (x y : ℕ) : Set (TelPlace → ℕ) :=
  { q ∈ telHS₁ x y | q .CA = 0 }

/-- Third refined home space `HS₃ = { q ∈ HS₂ | q(PU) = 0 }` (`main.tex:983`). -/
def telHS₃ (x y : ℕ) : Set (TelPlace → ℕ) :=
  { q ∈ telHS₂ x y | q .PU = 0 }

private theorem tel_step_t5_t9 :
    telNet.toLTS.CanReach (telUnit .S) (telUnit .WLA + telUnit .A) := by
  have h5 : telNet.toLTS.CanReach (telUnit .S) (telUnit .WLA + telUnit .R) := by
    convert canReach_of_single_fire telNet .t₅ using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have h9 : telNet.toLTS.CanReach (telUnit .R + telUnit .WLA) (telUnit .A + telUnit .WLA) := by
    have h := PetriNet.toLTS_canReach_add (r := telUnit .WLA) (canReach_of_single_fire telNet .t₉)
    convert h using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have hcomm1 : telUnit .WLA + telUnit .R = telUnit .R + telUnit .WLA := add_comm _ _
  have hcomm2 : telUnit .A + telUnit .WLA = telUnit .WLA + telUnit .A := add_comm _ _
  exact canReach_trans h5 (hcomm1 ▸ hcomm2 ▸ h9)

private theorem tel_step_t4_t9 :
    telNet.toLTS.CanReach (telUnit .CLA) (telUnit .WLA + telUnit .A) := by
  have h4 : telNet.toLTS.CanReach (telUnit .CLA) (telUnit .WLA + telUnit .R) := by
    convert canReach_of_single_fire telNet .t₄ using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have h9 : telNet.toLTS.CanReach (telUnit .R + telUnit .WLA) (telUnit .A + telUnit .WLA) := by
    have h := PetriNet.toLTS_canReach_add (r := telUnit .WLA) (canReach_of_single_fire telNet .t₉)
    convert h using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have hcomm1 : telUnit .WLA + telUnit .R = telUnit .R + telUnit .WLA := add_comm _ _
  have hcomm2 : telUnit .A + telUnit .WLA = telUnit .WLA + telUnit .A := add_comm _ _
  exact canReach_trans h4 (hcomm1 ▸ hcomm2 ▸ h9)

private theorem tel_step_t9 : telNet.toLTS.CanReach (telUnit .R) (telUnit .A) := by
  convert canReach_of_single_fire telNet .t₉ using 1 <;>
    · funext p; cases p <;> simp [telNet, telUnit]

private theorem tel_step_t8 : telNet.toLTS.CanReach (telUnit .CA) (telUnit .F) := by
  convert canReach_of_single_fire telNet .t₈ using 1 <;>
    · funext p; cases p <;> simp [telNet, telUnit]

private theorem tel_step_t6 : telNet.toLTS.CanReach (telUnit .WLA + telUnit .F) (telUnit .LA) := by
  convert canReach_of_single_fire telNet .t₆ using 1 <;>
    · funext p; cases p <;> simp [telNet, telUnit]

private theorem tel_step_t7_t5_t9_t8 :
    telNet.toLTS.CanReach (telUnit .A + telUnit .PU)
      (telUnit .A + (telUnit .WLA + telUnit .F)) := by
  have h7 : telNet.toLTS.CanReach (telUnit .A + telUnit .PU) (telUnit .S + telUnit .CA) := by
    convert canReach_of_single_fire telNet .t₇ using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have h59 := PetriNet.toLTS_canReach_add (r := telUnit .CA) tel_step_t5_t9
  have h8 := PetriNet.toLTS_canReach_add (r := telUnit .WLA + telUnit .A) tel_step_t8
  have hc1 : (telUnit .WLA + telUnit .A) + telUnit .CA =
      telUnit .CA + (telUnit .WLA + telUnit .A) := add_comm _ _
  have hc2 : telUnit .F + (telUnit .WLA + telUnit .A) =
      telUnit .A + (telUnit .WLA + telUnit .F) := by
    funext p; simp only [Pi.add_apply]; omega
  exact canReach_trans h7 (canReach_trans h59 (hc1 ▸ hc2 ▸ h8))

private theorem tel_step_t1_t7_t2 :
    telNet.toLTS.CanReach (telUnit .LA + telUnit .A) (telUnit .CLA + telUnit .CA) := by
  have h1 : telNet.toLTS.CanReach (telUnit .LA + telUnit .A) (telUnit .PU + telUnit .A) := by
    have h := PetriNet.toLTS_canReach_add (r := telUnit .A) (canReach_of_single_fire telNet .t₁)
    convert h using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have h7 : telNet.toLTS.CanReach (telUnit .PU + telUnit .A) (telUnit .S + telUnit .CA) := by
    convert canReach_of_single_fire telNet .t₇ using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have h2 : telNet.toLTS.CanReach (telUnit .S + telUnit .CA) (telUnit .CLA + telUnit .CA) := by
    have h := PetriNet.toLTS_canReach_add (r := telUnit .CA) (canReach_of_single_fire telNet .t₂)
    convert h using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  exact canReach_trans h1 (canReach_trans h7 h2)

private theorem tel_step_t1_t7_t5_t9 :
    telNet.toLTS.CanReach (telUnit .A + telUnit .LA)
      (telUnit .A + (telUnit .WLA + telUnit .CA)) := by
  have h1 : telNet.toLTS.CanReach (telUnit .A + telUnit .LA) (telUnit .A + telUnit .PU) := by
    have h := PetriNet.toLTS_canReach_add (r := telUnit .A) (canReach_of_single_fire telNet .t₁)
    convert h using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have h7 : telNet.toLTS.CanReach (telUnit .A + telUnit .PU) (telUnit .S + telUnit .CA) := by
    convert canReach_of_single_fire telNet .t₇ using 1 <;>
      · funext p; cases p <;> simp [telNet, telUnit]
  have h59 := PetriNet.toLTS_canReach_add (r := telUnit .CA) tel_step_t5_t9
  have hc : (telUnit .WLA + telUnit .A) + telUnit .CA =
      telUnit .A + (telUnit .WLA + telUnit .CA) := by
    funext p; simp only [Pi.add_apply]; omega
  exact canReach_trans h1 (canReach_trans h7 (hc ▸ h59))

/-- Every state in `HS₀` reaches a state in `HS₁` via `σ₁ = (t₅t₉)^{q(S)}(t₄t₉)^{q(CLA)}t₉^{q(R)}`
(`main.tex:972-975`). -/
theorem telHS₀_refines_telHS₁ (x y : ℕ) :
    ∀ q ∈ telHS₀ x y, ∃ q₁ ∈ telHS₁ x y, telNet.toLTS.CanReach q q₁ := by
  intro q hq
  let rem : TelPlace → ℕ := fun p =>
    match p with
    | .S | .CLA | .R => 0
    | _ => q p
  have hq_split : q =
      q .S • telUnit .S + (q .CLA • telUnit .CLA + (q .R • telUnit .R + rem)) := by
    funext p; cases p <;> simp [telUnit, rem]
  have h1 := PetriNet.toLTS_canReach_add
    (r := q .CLA • telUnit .CLA + (q .R • telUnit .R + rem))
    (canReach_iter_delta telNet _ _ tel_step_t5_t9 (q .S))
  let r₁ := q .S • (telUnit .WLA + telUnit .A)
  have h2 := PetriNet.toLTS_canReach_add
    (r := r₁ + (q .R • telUnit .R + rem))
    (canReach_iter_delta telNet _ _ tel_step_t4_t9 (q .CLA))
  let r₂ := q .CLA • (telUnit .WLA + telUnit .A)
  have h3 := PetriNet.toLTS_canReach_add
    (r := r₂ + r₁ + rem)
    (canReach_iter_delta telNet _ _ tel_step_t9 (q .R))
  have hc1 : r₁ + (q .CLA • telUnit .CLA + (q .R • telUnit .R + rem)) =
      q .CLA • telUnit .CLA + (r₁ + (q .R • telUnit .R + rem)) := by
    funext p; simp only [Pi.add_apply]; omega
  have hc2 : r₂ + (r₁ + (q .R • telUnit .R + rem)) =
      q .R • telUnit .R + (r₂ + r₁ + rem) := by
    funext p; simp only [Pi.add_apply]; omega
  let q₁ := q .R • telUnit .A + (r₂ + r₁ + rem)
  have hreach : telNet.toLTS.CanReach q q₁ := by
    rw [hq_split]
    exact canReach_trans h1 (canReach_trans (hc1 ▸ h2) (hc2 ▸ h3))
  refine ⟨q₁, ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, hreach⟩
  · rw [dotProduct_eq_of_canReach telF₁_isPosSemiflow hreach]; exact hq.1
  · rw [dotProduct_eq_of_canReach telF₂_isPosSemiflow hreach]; exact hq.2.1
  · rw [dotProduct_eq_of_canReach telF₃_isPosSemiflow hreach]; exact hq.2.2
  · simp [q₁, r₁, r₂, telUnit, rem]
  · simp [q₁, r₁, r₂, telUnit, rem]
  · simp [q₁, r₁, r₂, telUnit, rem]

/-- Every state in `HS₁` reaches a state in `HS₂` via `σ₂ = t₈^{q(CA)}` (`main.tex:977-978`). -/
theorem telHS₁_refines_telHS₂ (x y : ℕ) :
    ∀ q₁ ∈ telHS₁ x y, ∃ q₂ ∈ telHS₂ x y, telNet.toLTS.CanReach q₁ q₂ := by
  intro q₁ hq₁
  let rem : TelPlace → ℕ := fun p => if p = .CA then 0 else q₁ p
  have hsplit : q₁ = q₁ .CA • telUnit .CA + rem := by
    funext p; cases p <;> simp [telUnit, rem]
  let q₂ := q₁ .CA • telUnit .F + rem
  have hreach : telNet.toLTS.CanReach q₁ q₂ := by
    rw [hsplit]
    exact PetriNet.toLTS_canReach_add (canReach_iter_delta telNet _ _ tel_step_t8 (q₁ .CA))
  refine ⟨q₂, ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, hreach⟩
  · rw [dotProduct_eq_of_canReach telF₁_isPosSemiflow hreach]; exact hq₁.1.1
  · rw [dotProduct_eq_of_canReach telF₂_isPosSemiflow hreach]; exact hq₁.1.2.1
  · rw [dotProduct_eq_of_canReach telF₃_isPosSemiflow hreach]; exact hq₁.1.2.2
  · simp [q₂, telUnit, rem, hq₁.2.1]
  · simp [q₂, telUnit, rem, hq₁.2.2.1]
  · simp [q₂, telUnit, rem, hq₁.2.2.2]
  · simp [q₂, telUnit, rem]

/-- Every state in `HS₂` reaches a state in `HS₃` via `σ₃ = (t₇t₅t₉t₈)^{q(PU)}` when `y > 0`
(`main.tex:980-983`). -/
theorem telHS₂_refines_telHS₃ (x : ℕ) {y : ℕ} (hy : 0 < y) :
    ∀ q₂ ∈ telHS₂ x y, ∃ q₃ ∈ telHS₃ x y, telNet.toLTS.CanReach q₂ q₃ := by
  intro q₂ hq₂
  have hA_eq : q₂ .A = y := by
    have h3 := hq₂.1.1.2.2
    rw [telF₃_dotProduct, hq₂.1.2.1, hq₂.1.2.2.1, hq₂.1.2.2.2] at h3
    omega
  let rem : TelPlace → ℕ := fun p =>
    match p with
    | .A => y - 1
    | .PU => 0
    | _ => q₂ p
  have hsplit : q₂ = (telUnit .A + q₂ .PU • telUnit .PU) + rem := by
    funext p; cases p <;> simp [telUnit, rem]
    omega
  let q₃ := (telUnit .A + q₂ .PU • (telUnit .WLA + telUnit .F)) + rem
  have hreach : telNet.toLTS.CanReach q₂ q₃ := by
    rw [hsplit]
    exact PetriNet.toLTS_canReach_add
      (canReach_iter_catalyst telNet _ _ _ tel_step_t7_t5_t9_t8 (q₂ .PU))
  refine ⟨q₃, ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, hreach⟩
  · rw [dotProduct_eq_of_canReach telF₁_isPosSemiflow hreach]; exact hq₂.1.1.1
  · rw [dotProduct_eq_of_canReach telF₂_isPosSemiflow hreach]; exact hq₂.1.1.2.1
  · rw [dotProduct_eq_of_canReach telF₃_isPosSemiflow hreach]; exact hq₂.1.1.2.2
  · simp [q₃, telUnit, rem, hq₂.1.2.1]
  · simp [q₃, telUnit, rem, hq₂.1.2.2.1]
  · simp [q₃, telUnit, rem, hq₂.1.2.2.2]
  · simp [q₃, telUnit, rem, hq₂.2]
  · simp [q₃, telUnit, rem]

/-- Every state in `HS₃` reaches `q₀ = telInit x y` via `σ₄ = t₆^{q(F)}` (`main.tex:984-986`). -/
theorem telHS₃_reaches_init (x y : ℕ) :
    ∀ q₃ ∈ telHS₃ x y, telNet.toLTS.CanReach q₃ (telInit x y) := by
  intro q₃ hq₃
  have h1 := hq₃.1.1.1.1
  have h2 := hq₃.1.1.1.2.1
  have h3 := hq₃.1.1.1.2.2
  rw [telF₁_dotProduct, hq₃.1.1.2.1, hq₃.1.1.2.2.1, hq₃.2] at h1
  rw [telF₂_dotProduct, hq₃.1.2, hq₃.2] at h2
  rw [telF₃_dotProduct, hq₃.1.1.2.1, hq₃.1.1.2.2.1, hq₃.1.1.2.2.2] at h3
  have hWLA_eq_F : q₃ .WLA = q₃ .F := by omega
  have hLA_add_F : q₃ .LA + q₃ .F = x := by omega
  have hA_eq : q₃ .A = y := by omega
  let rem : TelPlace → ℕ := fun p =>
    match p with
    | .LA => q₃ .LA
    | .A => y
    | _ => 0
  have hsplit : q₃ = q₃ .F • (telUnit .WLA + telUnit .F) + rem := by
    funext p; cases p <;>
      simp [telUnit, rem, hq₃.1.1.2.1, hq₃.1.1.2.2.1, hq₃.1.1.2.2.2, hq₃.1.2, hq₃.2,
        hWLA_eq_F, hA_eq]
  have htarget : q₃ .F • telUnit .LA + rem = telInit x y := by
    funext p; cases p <;> simp [telUnit, rem, telInit]
    omega
  rw [hsplit, ← htarget]
  exact PetriNet.toLTS_canReach_add (canReach_iter_delta telNet _ _ tel_step_t6 (q₃ .F))

/-- `q₀ = telInit x y` is a home state of `TEL(x,y)` whenever `y > 0` (`main.tex:986`). -/
theorem telNet_init_isHomeState (x : ℕ) {y : ℕ} (hy : 0 < y) :
    IsHomeState telNet.toLTS (telInit x y) := by
  have hHS₀ : IsHomeSpace telNet.toLTS {telInit x y} (telHS₀ x y) := by
    rw [isHomeSpace_singleton_iff]
    intro q hq
    exact ⟨q, telNet_invariants x y (mem_reachabilitySet_singleton_iff.mpr hq),
      Cslib.LTS.CanReach.refl _ q⟩
  have hHS₁ := isHomeSpace_of_refinement hHS₀ (telHS₀_refines_telHS₁ x y)
  have hHS₂ := isHomeSpace_of_refinement hHS₁ (telHS₁_refines_telHS₂ x y)
  have hHS₃ := isHomeSpace_of_refinement hHS₂ (telHS₂_refines_telHS₃ x hy)
  have hHS₄ : IsHomeSpace telNet.toLTS {telInit x y} {telInit x y} :=
    isHomeSpace_of_refinement hHS₃ fun q₃ hq₃ =>
      ⟨telInit x y, Set.mem_singleton _, telHS₃_reaches_init x y q₃ hq₃⟩
  rw [isHomeState_iff]
  intro q hq
  rcases (isHomeSpace_singleton_iff.mp hHS₄) q hq with ⟨h, hh, hqh⟩
  rwa [Set.mem_singleton_iff.mp hh] at hqh

/-- `TEL(x,y)` is live for all `x > 0` and `y > 0` (`main.tex:961,991`). -/
theorem telNet_isLive {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    telNet.IsLiveNet (telInit x y) := by
  have hhome := telNet_init_isHomeState x hy
  rw [telNet.isLiveNet_iff]
  intro t
  rw [isLiveTransition_iff_appearsInLRG_of_isHomeState hhome, appearsInLRG_iff]
  let q₀ := telInit x y
  have hen1 : telNet.IsEnabled q₀ .t₁ := by
    rw [telNet.isEnabled_iff]; intro p; cases p <;> simp [telNet, q₀, telInit]; omega
  let q₁ := telNet.fire q₀ .t₁
  have h01 : telNet.toLTS.CanReach q₀ q₁ := canReach_of_tr (telNet.toLTS_tr_fire hen1)
  have hen7 : telNet.IsEnabled q₁ .t₇ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₁, q₀, telInit, PetriNet.fire_apply]; omega
  let q₂ := telNet.fire q₁ .t₇
  have h02 : telNet.toLTS.CanReach q₀ q₂ := canReach_stepR h01 (telNet.toLTS_tr_fire hen7)
  have hen2 : telNet.IsEnabled q₂ .t₂ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  have hen5 : telNet.IsEnabled q₂ .t₅ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  have hen8 : telNet.IsEnabled q₂ .t₈ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  let q₃ := telNet.fire q₂ .t₂
  have h03 : telNet.toLTS.CanReach q₀ q₃ := canReach_stepR h02 (telNet.toLTS_tr_fire hen2)
  have hen4 : telNet.IsEnabled q₃ .t₄ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₃, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  have hen8_3 : telNet.IsEnabled q₃ .t₈ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₃, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  let q₄ := telNet.fire q₃ .t₈
  have h04 : telNet.toLTS.CanReach q₀ q₄ := canReach_stepR h03 (telNet.toLTS_tr_fire hen8_3)
  have hen3 : telNet.IsEnabled q₄ .t₃ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₄, q₃, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  have hen4_4 : telNet.IsEnabled q₄ .t₄ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₄, q₃, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  let q₅ := telNet.fire q₄ .t₄
  have h05 : telNet.toLTS.CanReach q₀ q₅ := canReach_stepR h04 (telNet.toLTS_tr_fire hen4_4)
  have hen6 : telNet.IsEnabled q₅ .t₆ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₅, q₄, q₃, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  have hen9 : telNet.IsEnabled q₅ .t₉ := by
    rw [telNet.isEnabled_iff]
    intro p; cases p <;> simp [telNet, q₅, q₄, q₃, q₂, q₁, q₀, telInit, PetriNet.fire_apply]
  cases t
  · exact ⟨q₀, subset_reachabilitySet _ _ rfl, _, telNet.toLTS_tr_fire hen1⟩
  · exact ⟨q₂, mem_reachabilitySet_singleton_iff.mpr h02, _, telNet.toLTS_tr_fire hen2⟩
  · exact ⟨q₄, mem_reachabilitySet_singleton_iff.mpr h04, _, telNet.toLTS_tr_fire hen3⟩
  · exact ⟨q₃, mem_reachabilitySet_singleton_iff.mpr h03, _, telNet.toLTS_tr_fire hen4⟩
  · exact ⟨q₂, mem_reachabilitySet_singleton_iff.mpr h02, _, telNet.toLTS_tr_fire hen5⟩
  · exact ⟨q₅, mem_reachabilitySet_singleton_iff.mpr h05, _, telNet.toLTS_tr_fire hen6⟩
  · exact ⟨q₁, mem_reachabilitySet_singleton_iff.mpr h01, _, telNet.toLTS_tr_fire hen7⟩
  · exact ⟨q₂, mem_reachabilitySet_singleton_iff.mpr h02, _, telNet.toLTS_tr_fire hen8⟩
  · exact ⟨q₅, mem_reachabilitySet_singleton_iff.mpr h05, _, telNet.toLTS_tr_fire hen9⟩

/-- Property `𝒫₁(x,y)` for `TEL(x,y)` (`main.tex:963,1002-1003`):
whenever `y > 0` and `z ≤ min(x, y)`, `{q | q(CLA) = z ∧ q(CA) = z}` is a `{q₀}`-home space. -/
theorem telNet_propP1 (x : ℕ) {y : ℕ} (hy : 0 < y) {z : ℕ} (hz : z ≤ min x y) :
    IsHomeSpace telNet.toLTS {telInit x y} { q | q .CLA = z ∧ q .CA = z } := by
  have hhome := isHomeState_iff.mp (telNet_init_isHomeState x hy)
  rw [isHomeSpace_singleton_iff]
  intro q hq
  let rem : TelPlace → ℕ := fun p =>
    match p with
    | .LA => x - z
    | .A => y - z
    | _ => 0
  have hzx : z ≤ x := le_trans hz (min_le_left x y)
  have hzy : z ≤ y := le_trans hz (min_le_right x y)
  have hsplit : telInit x y = z • (telUnit .LA + telUnit .A) + rem := by
    funext p; cases p <;> simp [telInit, telUnit, rem] <;> omega
  let qz := z • (telUnit .CLA + telUnit .CA) + rem
  have hreach : telNet.toLTS.CanReach (telInit x y) qz := by
    rw [hsplit]
    exact PetriNet.toLTS_canReach_add (canReach_iter_delta telNet _ _ tel_step_t1_t7_t2 z)
  exact ⟨qz, ⟨by simp [qz, telUnit, rem], by simp [qz, telUnit, rem]⟩,
    canReach_trans (hhome q hq) hreach⟩

/-- `CLA` belongs to the maximum semiflow support of `TEL`. -/
theorem telNet_CLA_mem_maxSupport : TelPlace.CLA ∈ telNet.maxSemiflowSupport :=
  telNet.mem_maxSemiflowSupport_iff.mpr ⟨telF₁, telF₁_isPosSemiflow, by simp [telF₁]⟩

/-- `CA` belongs to the maximum semiflow support of `TEL`. -/
theorem telNet_CA_mem_maxSupport : TelPlace.CA ∈ telNet.maxSemiflowSupport :=
  telNet.mem_maxSemiflowSupport_iff.mpr ⟨telF₂, telF₂_isPosSemiflow, by simp [telF₂]⟩

/-- Computing `μ(CLA, q₀) = min(x, y)` for `TEL(x,y)` via Theorem 4
and `𝒢ℬ₁` (`main.tex:1005-1009`). -/
theorem telNet_mu_CLA (x y : ℕ) :
    telNet.minSemiflowBound .CLA (telInit x y) telNet_CLA_mem_maxSupport =
      ((min x y : ℕ) : ℚ) := by
  have hleast := minSemiflowBound_isLeast_generatingSet
    (isGeneratingSetOver_nnrat_of_nat telGB₁_isGeneratingSet_nat)
    (telInit x y) telNet_CLA_mem_maxSupport
  have h1_ratio : semiflowRatio telF₁ (telInit x y) .CLA = (x : ℚ) := by
    rw [semiflowRatio_of_eq_one (by rfl)]; simp [telF₁_dotProduct, telInit]
  have h3_ratio : semiflowRatio telF₃ (telInit x y) .CLA = (y : ℚ) := by
    rw [semiflowRatio_of_eq_one (by rfl)]; simp [telF₃_dotProduct, telInit]
  have hmin_least :
      IsLeast { r : ℚ | ∃ e ∈ telGB₁, e .CLA ≠ 0 ∧ r = semiflowRatio e (telInit x y) .CLA }
        ((min x y : ℕ) : ℚ) := by
    refine ⟨?_, ?_⟩
    · rcases le_total x y with hxy | hyx
      · refine ⟨telF₁, by simp [telGB₁], by simp [telF₁], ?_⟩
        rw [h1_ratio, min_eq_left hxy]
      · refine ⟨telF₃, by simp [telGB₁], by simp [telF₃], ?_⟩
        rw [h3_ratio, min_eq_right hyx]
    · rintro r ⟨e, he, heCLA, rfl⟩
      simp only [telGB₁, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · rw [h1_ratio]; exact_mod_cast min_le_left x y
      · simp [telF₂] at heCLA
      · rw [h3_ratio]; exact_mod_cast min_le_right x y
  exact hleast.unique hmin_least

/-- First half of `𝒫₂(x,y)` for `TEL(x,y)` (`main.tex:1007-1009`):
`∀ q ∈ RS(TEL(x,y), q₀), q(CLA) ≤ min(x, y)`. -/
theorem telNet_CLA_le_min (x y : ℕ) {q : TelPlace → ℕ}
    (hq : q ∈ ReachabilitySet telNet.toLTS {telInit x y}) : q .CLA ≤ min x y := by
  have hle := marking_le_minSemiflowBound telNet_CLA_mem_maxSupport hq
  rw [telNet_mu_CLA] at hle
  exact_mod_cast hle

/-- Computing `μ(CA, q₀) = x` for `TEL(x,y)` via Theorem 4
and `𝒢ℬ₁` (`main.tex:1013-1014`). -/
theorem telNet_mu_CA (x y : ℕ) :
    telNet.minSemiflowBound .CA (telInit x y) telNet_CA_mem_maxSupport = (x : ℚ) := by
  have hleast := minSemiflowBound_isLeast_generatingSet
    (isGeneratingSetOver_nnrat_of_nat telGB₁_isGeneratingSet_nat)
    (telInit x y) telNet_CA_mem_maxSupport
  have h2_ratio : semiflowRatio telF₂ (telInit x y) .CA = (x : ℚ) := by
    rw [semiflowRatio_of_eq_one (by rfl)]; simp [telF₂_dotProduct, telInit]
  have hmin_least :
      IsLeast { r : ℚ | ∃ e ∈ telGB₁, e .CA ≠ 0 ∧ r = semiflowRatio e (telInit x y) .CA }
        (x : ℚ) := by
    refine ⟨⟨telF₂, by simp [telGB₁], by simp [telF₂], h2_ratio.symm⟩, ?_⟩
    rintro r ⟨e, he, heCA, rfl⟩
    simp only [telGB₁, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · simp [telF₁] at heCA
    · rw [h2_ratio]
    · simp [telF₃] at heCA
  exact hleast.unique hmin_least

/-- Upper bound `q(CA) ≤ x` for `TEL(x,y)` (`main.tex:1013`). -/
theorem telNet_CA_le_x (x y : ℕ) {q : TelPlace → ℕ}
    (hq : q ∈ ReachabilitySet telNet.toLTS {telInit x y}) : q .CA ≤ x := by
  have hle := marking_le_minSemiflowBound telNet_CA_mem_maxSupport hq
  rw [telNet_mu_CA] at hle
  exact_mod_cast hle

/-- Reachability of `q(CA) = x` in `TEL(x,y)` when `y > 0` (`main.tex:1015`), via
`(t₁t₇t₅t₉)^x`. -/
theorem telNet_CA_eq_x_reachable (x : ℕ) {y : ℕ} (hy : 0 < y) :
    ∃ q ∈ ReachabilitySet telNet.toLTS {telInit x y}, q .CA = x := by
  let rem : TelPlace → ℕ := fun p => if p = .A then y - 1 else 0
  have hsplit : telInit x y = (telUnit .A + x • telUnit .LA) + rem := by
    funext p; cases p <;> simp [telInit, telUnit, rem]
    omega
  let qx := (telUnit .A + x • (telUnit .WLA + telUnit .CA)) + rem
  have hreach : telNet.toLTS.CanReach (telInit x y) qx := by
    rw [hsplit]
    exact PetriNet.toLTS_canReach_add
      (canReach_iter_catalyst telNet _ _ _ tel_step_t1_t7_t5_t9 x)
  exact ⟨qx, mem_reachabilitySet_singleton_iff.mpr hreach, by simp [qx, telUnit, rem]⟩

/-- Failure of `𝒫₂(x,y)` for `TEL(x,y)` whenever `x > y > 0` (`main.tex:1015`):
a reachable marking has `q(CA) = x > min(x, y)`. -/
theorem telNet_not_propP2_of_gt {x y : ℕ} (hy : 0 < y) (hgt : y < x) :
    ∃ q ∈ ReachabilitySet telNet.toLTS {telInit x y}, min x y < q .CA := by
  rcases telNet_CA_eq_x_reachable x hy with ⟨q, hq, hCA⟩
  exact ⟨q, hq, by omega⟩

end TEL

end Papers.arxiv_2403_11779
