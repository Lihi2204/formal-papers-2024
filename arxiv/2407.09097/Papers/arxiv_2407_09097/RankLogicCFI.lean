module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.RankLogic
import Papers.arxiv_2407_09097.RankLogicCFIDef
import Papers.arxiv_2407_09097.RankLogicChar
import Papers.arxiv_2407_09097.ExpanderClosure
import Papers.arxiv_2407_09097.Tseitin
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Inexpressibility of `CSP(ℤ_p^[r])` in Characteristic-`P` Rank Logic (Grädel–Pakusa 2019)

This module completes the unconditional proof (under standard Lean axioms) that for every set of
primes `P`, every prime `p ∉ P`, and every arity `r ≥ 3`, the coset-CSP `CSP(ℤ_p^[r])` is not
definable in characteristic-`P` rank logic `FPR_P` (`not_fprDefinable_cosetCSP_zmod`, used in
Lemma 5.3), using the `ℤ_p`-CFI structures from `RankLogicCFIDef` and the splitting-field
character-eigenspace intertwiner theorem (`matrix_rank_eq_of_char_intertwiner`) from
`RankLogicChar`.
-/

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset SimpleGraph CategoryTheory
open Cslib.Logic Cslib.Logic.FO

section Indistinguishability

variable {p : ℕ} [Fact p.Prime] {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (H : GraphOrientation G) (hreg : ∀ v : V, (incEdgeFinset G v).card = 3)

/-- Variable-count budget required for an `FPR_P` formula over `CFIPLang`. -/
private def fprBudget {P : Set ℕ} :
    ∀ {Γ : List ℕ} {α : Type}, FPRFormula CFIPLang P Γ α → ℕ → ℕ
  | _, _, .ofFO ψ, n => n + foDepth ψ
  | _, _, .rel _ _, n => n
  | _, _, .neg φ, n => fprBudget φ n
  | _, _, .conj φ ψ, n => max (fprBudget φ n) (fprBudget ψ n)
  | _, _, .ex φ, n => fprBudget φ (n + 1)
  | _, _, .op (.ifp k) body _, n => fprBudget (body 0) (n + k)
  | _, _, .op (.rankPred q _ _ m dims _) body _, n =>
    let bBody := Finset.univ.sup fun s : Fin (m * q) ↦
      let i : Fin m := ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩
      fprBudget (body s) (n + ((dims i).1 + (dims i).2))
    let bRank := n + 2 * (Finset.univ.sup fun i : Fin m ↦ (dims i).1 + (dims i).2) + 1
    max bBody bRank

omit [DecidableEq V] in
/-- Extending a linear functional `χ` on `CycleShifts H X` that vanishes on `CycleShifts H X'`
(`X ⊆ X'`) to a linear functional on all edge flows vanishing outside `X'`. -/
private theorem exists_char_extension (X X' : Finset G.edgeSet) (_hXX' : X ⊆ X')
    (χ : CycleShifts p H X →ₗ[ZMod p] ZMod p)
    (hvan : ∀ τ : CycleShifts p H X, (∀ e ∈ X', τ.1 e = 0) → χ τ = 0) :
    ∃ χtilde : (G.edgeSet → ZMod p) →ₗ[ZMod p] ZMod p,
      (∀ τ : CycleShifts p H X, χtilde τ.1 = χ τ) ∧
      (∀ σ : G.edgeSet → ZMod p, (∀ e ∈ X', σ e = 0) → χtilde σ = 0) := by
  let E := G.edgeSet → ZMod p
  let W : Submodule (ZMod p) E :=
    { carrier := {σ | ∀ e ∈ X', σ e = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {a b} ha hb e he ↦ by
        change a e + b e = 0; rw [ha e he, hb e he, add_zero]
      smul_mem' := fun c {a} ha e he ↦ by
        change c * a e = 0; rw [ha e he, mul_zero] }
  let S : Submodule (ZMod p) E := CycleShifts p H X ⊔ W
  have hwell : ∀ (τ₁ τ₂ : CycleShifts p H X) (w₁ w₂ : W),
      τ₁.1 + w₁.1 = τ₂.1 + w₂.1 → χ τ₁ = χ τ₂ := by
    intro τ₁ τ₂ w₁ w₂ hEq
    have hdiff : ∀ e ∈ X', (τ₁ - τ₂).1 e = 0 := fun e he ↦ by
      have he' := congrFun hEq e
      change τ₁.1 e + w₁.1 e = τ₂.1 e + w₂.1 e at he'
      rw [w₁.2 e he, w₂.2 e he, add_zero, add_zero] at he'
      change τ₁.1 e - τ₂.1 e = 0
      exact sub_eq_zero.mpr he'
    exact sub_eq_zero.mp ((map_sub χ τ₁ τ₂).symm.trans (hvan (τ₁ - τ₂) hdiff))
  have hexS : ∀ s : S, ∃ τ : CycleShifts p H X, ∃ w : W, τ.1 + w.1 = s.1 := fun s ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp s.2
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩
  let fFun : S → ZMod p := fun s ↦ χ (hexS s).choose
  have hfFun : ∀ (s : S) (τ : CycleShifts p H X) (w : W), τ.1 + w.1 = s.1 → fFun s = χ τ := by
    intro s τ w h
    exact hwell (hexS s).choose τ (hexS s).choose_spec.choose w
      ((hexS s).choose_spec.choose_spec.trans h.symm)
  let fS : S →ₗ[ZMod p] ZMod p :=
    { toFun := fFun
      map_add' := fun s₁ s₂ ↦ by
        have h1 := (hexS s₁).choose_spec.choose_spec
        have h2 := (hexS s₂).choose_spec.choose_spec
        have hadd : ((hexS s₁).choose + (hexS s₂).choose).1 +
            ((hexS s₁).choose_spec.choose + (hexS s₂).choose_spec.choose).1 = (s₁ + s₂).1 := by
          change ((hexS s₁).choose.1 + (hexS s₂).choose.1) +
              ((hexS s₁).choose_spec.choose.1 + (hexS s₂).choose_spec.choose.1) = s₁.1 + s₂.1
          rw [add_add_add_comm, h1, h2]
        rw [hfFun (s₁ + s₂) _ _ hadd, map_add]
      map_smul' := fun c s ↦ by
        have h1 := (hexS s).choose_spec.choose_spec
        have hsm : (c • (hexS s).choose).1 + (c • (hexS s).choose_spec.choose).1 = (c • s).1 := by
          change c • (hexS s).choose.1 + c • (hexS s).choose_spec.choose.1 = c • s.1
          rw [← smul_add, h1]
        rw [hfFun (c • s) _ _ hsm, map_smul]; rfl }
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl S
  let projS : E →ₗ[ZMod p] S := Submodule.projectionOnto S Q hQ
  refine ⟨fS.comp projS, fun τ ↦ ?_, fun σ hσ ↦ ?_⟩
  · have hmem : τ.1 ∈ S := Submodule.mem_sup_left τ.2
    have hpj : projS τ.1 = ⟨τ.1, hmem⟩ := Submodule.projectionOnto_apply_left hQ ⟨τ.1, hmem⟩
    simp only [LinearMap.comp_apply, hpj]
    exact hfFun ⟨τ.1, hmem⟩ τ 0 (add_zero _)
  · have hmem : σ ∈ S := Submodule.mem_sup_right hσ
    have hpj : projS σ = ⟨σ, hmem⟩ := Submodule.projectionOnto_apply_left hQ ⟨σ, hmem⟩
    simp only [LinearMap.comp_apply, hpj]
    exact (hfFun ⟨σ, hmem⟩ 0 ⟨σ, hσ⟩ (zero_add _)).trans (map_zero χ)

/-- Main induction: for every `FPR_P` formula `φ` over `CFIPLang` (with `p ∉ P`), if `G` is a
sufficiently large `3`-regular `2`-connected `c`-closed graph, then `φ` cannot distinguish
`RobEquiv` tuples between the untwisted and twisted `ℤ_p`-CFI structures. -/
private theorem robEquiv_realize {P : Set ℕ} (hp : p ∉ P) (h2 : G.IsVertexConnected 2) {c : ℝ}
    (hc : 0 ≤ c) (hclosed : IsClosedWithSlack G c 0) (v₀ : V) :
    ∀ {Γ : List ℕ} {α : Type} (φ : FPRFormula CFIPLang P Γ α) [Fintype α]
      (x : α → CFIPCarrier p H hreg 0)
      (y : α → CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))
      (ρ₀ : Operator.RelEnv Γ (CFIPCarrier p H hreg 0))
      (ρ₁ : Operator.RelEnv Γ (CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))),
      RobEquiv H hreg v₀ x y →
      RelRobCompat H hreg v₀ x y ρ₀ ρ₁ →
      c * (3 * (fprBudget φ (Fintype.card α) : ℝ)) < ((Fintype.card V / 3 : ℕ) : ℝ) →
      2 * (3 * fprBudget φ (Fintype.card α)) < Fintype.card V / 3 →
      let _ := cfiPStruct p H hreg 0
      let _ := cfiPStruct p H hreg (fun v ↦ if v = v₀ then 1 else 0)
      (φ.Realize (fprInterp P (CFIPCarrier p H hreg 0)) ρ₀ x ↔
       φ.Realize (fprInterp P (CFIPCarrier p H hreg (fun v ↦ if v = v₀ then 1 else 0))) ρ₁ y) := by
  let A₀ := CFIPCarrier p H hreg (0 : V → ZMod p)
  let lam₁ : V → ZMod p := fun v ↦ if v = v₀ then 1 else 0
  let A₁ := CFIPCarrier p H hreg lam₁
  let _ := cfiPStruct p H hreg (0 : V → ZMod p)
  let _ := cfiPStruct p H hreg lam₁
  intro Γ α φ
  induction φ with
  | @ofFO _ α' ψ =>
    intro _ x y ρ₀ ρ₁ hrob _ hsm hinc
    simp only [Operator.Formula.realize_ofFO, Formula.Realize]
    have hrob' : RobEquiv H hreg v₀ (Sum.elim x Fin.elim0) (Sum.elim y Fin.elim0) := by
      let f : α' ⊕ Fin 0 → α' := Sum.elim id Fin.elim0
      have hx : Sum.elim x Fin.elim0 = x ∘ f := funext fun u ↦ by
        cases u with
        | inl _ => rfl
        | inr j => exact Fin.elim0 j
      have hy : Sum.elim y Fin.elim0 = y ∘ f := funext fun u ↦ by
        cases u with
        | inl _ => rfl
        | inr j => exact Fin.elim0 j
      rw [hx, hy]
      exact robEquiv_reindex H hreg v₀ f hrob
    exact robEquiv_realize_boundedFormula H hreg h2 hc hclosed v₀ ψ x y Fin.elim0 Fin.elim0 hrob'
      (by simpa [fprBudget] using hsm) (by simpa [fprBudget] using hinc)
  | rel r args =>
    intro _ x y ρ₀ ρ₁ hrob hcompat _ _
    simp only [Operator.Formula.realize_rel]
    have hvar : ∀ i, ∃ a : _, args i = Term.var a := fun i ↦ by
      cases args i with
      | var a => exact ⟨a, rfl⟩
      | func f _ => exact isEmptyElim f
    choose a ha using hvar
    have hts0 : (fun i ↦ (args i).realize x) = x ∘ a := funext fun i ↦ by rw [ha i]; rfl
    have hts1 : (fun i ↦ (args i).realize y) = y ∘ a := funext fun i ↦ by rw [ha i]; rfl
    rw [hts0, hts1]
    refine hcompat.1 r (x ∘ a) (y ∘ a) ?_
    have h0 : Sum.elim x (x ∘ a) = x ∘ Sum.elim id a := by
      funext u; rcases u with _ | _ <;> rfl
    have h1 : Sum.elim y (y ∘ a) = y ∘ Sum.elim id a := by
      funext u; rcases u with _ | _ <;> rfl
    rw [h0, h1]
    exact robEquiv_reindex H hreg v₀ (Sum.elim id a) hrob
  | neg φ ih =>
    intro _ x y ρ₀ ρ₁ hrob hcompat hsm hinc
    simp only [Operator.Formula.realize_neg]
    exact not_congr (ih x y ρ₀ ρ₁ hrob hcompat hsm hinc)
  | @conj _ α' φ₁ φ₂ ih₁ ih₂ =>
    intro _ x y ρ₀ ρ₁ hrob hcompat hsm hinc
    simp only [Operator.Formula.realize_conj]
    have hb1 : fprBudget φ₁ (Fintype.card α') ≤ fprBudget (φ₁.conj φ₂) (Fintype.card α') :=
      le_max_left _ _
    have hb2 : fprBudget φ₂ (Fintype.card α') ≤ fprBudget (φ₁.conj φ₂) (Fintype.card α') :=
      le_max_right _ _
    exact and_congr
      (ih₁ x y ρ₀ ρ₁ hrob hcompat
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hc) hsm)
        (by omega))
      (ih₂ x y ρ₀ ρ₁ hrob hcompat
        (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hc) hsm)
        (by omega))
  | @ex _ α' φ ih =>
    intro _ x y ρ₀ ρ₁ hrob hcompat hsm hinc
    simp only [Operator.Formula.realize_ex]
    have hcard_le : (tupleEdgeSupp H hreg x).card ≤ 3 * Fintype.card α' :=
      card_tupleEdgeSupp_le H hreg x
    have hb_ge : ∀ {Γ' : List ℕ} {β : Type} (ψ : FPRFormula CFIPLang P Γ' β) (m : ℕ),
        m ≤ fprBudget ψ m := by
      intro Γ' β ψ
      induction ψ with
      | ofFO _ => intro m; simp [fprBudget]
      | rel _ _ => intro m; exact le_rfl
      | neg _ ihψ => intro m; exact ihψ m
      | conj _ _ ih₁ _ => intro m; exact (ih₁ m).trans (le_max_left _ _)
      | ex _ ihψ => intro m; exact (Nat.le_succ m).trans (ihψ (m + 1))
      | op o body _ ihψ =>
        cases o with
        | ifp k => intro m; exact (Nat.le_add_right m k).trans (ihψ 0 (m + k))
        | rankPred _ _ _ _ _ _ =>
          intro m; simp only [fprBudget]; exact le_trans (by omega) (le_max_right _ _)
    have hle_b : Fintype.card α' + 1 ≤ fprBudget φ (Fintype.card α' + 1) := hb_ge φ _
    have hsm_ext : c * ((tupleEdgeSupp H hreg x).card + 3 : ℝ) <
        ((Fintype.card V / 3 : ℕ) : ℝ) := by
      have hle : ((tupleEdgeSupp H hreg x).card + 3 : ℝ) ≤
          (3 * (fprBudget φ.ex (Fintype.card α') : ℝ)) := by
        simp only [fprBudget]; exact_mod_cast (by omega : _ ≤ _)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hc) hsm
    have hinc_ext : 2 * ((tupleEdgeSupp H hreg x).card + 3) < Fintype.card V / 3 := by
      simp only [fprBudget] at hinc; omega
    have hcard_opt : Fintype.card (Option α') = Fintype.card α' + 1 := Fintype.card_option
    constructor
    · rintro ⟨z₀, hz₀⟩
      have heq0 : (fun o ↦ Option.elim o z₀ x) = Option.elim' z₀ x :=
        funext fun o ↦ by cases o <;> rfl
      rw [heq0] at hz₀
      obtain ⟨z₁, hrob'⟩ := robEquiv_extend_left H hreg h2 hc hclosed v₀ hrob z₀ hsm_ext hinc_ext
      have hcompat' : RelRobCompat H hreg v₀ (Option.elim' z₀ x) (Option.elim' z₁ y) ρ₀ ρ₁ :=
        relRobCompat_reindex H hreg v₀ some rfl rfl hcompat
      have heq1 : (fun o ↦ Option.elim o z₁ y) = Option.elim' z₁ y :=
        funext fun o ↦ by cases o <;> rfl
      refine ⟨z₁, ?_⟩
      rw [heq1]
      exact (ih (Option.elim' z₀ x) (Option.elim' z₁ y) ρ₀ ρ₁ hrob' hcompat'
        (by simpa [fprBudget, hcard_opt] using hsm)
        (by simpa [fprBudget, hcard_opt] using hinc)).mp hz₀
    · rintro ⟨z₁, hz₁⟩
      have heq1 : (fun o ↦ Option.elim o z₁ y) = Option.elim' z₁ y :=
        funext fun o ↦ by cases o <;> rfl
      rw [heq1] at hz₁
      obtain ⟨z₀, hrob'⟩ := robEquiv_extend_right H hreg h2 hc hclosed v₀ hrob z₁ hsm_ext hinc_ext
      have hcompat' : RelRobCompat H hreg v₀ (Option.elim' z₀ x) (Option.elim' z₁ y) ρ₀ ρ₁ :=
        relRobCompat_reindex H hreg v₀ some rfl rfl hcompat
      have heq0 : (fun o ↦ Option.elim o z₀ x) = Option.elim' z₀ x :=
        funext fun o ↦ by cases o <;> rfl
      refine ⟨z₀, ?_⟩
      rw [heq0]
      exact (ih (Option.elim' z₀ x) (Option.elim' z₁ y) ρ₀ ρ₁ hrob' hcompat'
        (by simpa [fprBudget, hcard_opt] using hsm)
        (by simpa [fprBudget, hcard_opt] using hinc)).mpr hz₁
  | @op _ α' o body args ih =>
    cases o with
    | ifp k =>
      intro _ x y ρ₀ ρ₁ hrob hcompat hsm hinc
      simp only [Operator.Formula.Realize, fprInterp_ifp]
      let step₀ : Set (Fin k → A₀) → Set (Fin k → A₀) := fun R ↦
        {xs | (body 0).Realize (fprInterp P A₀)
          (Operator.RelEnv.append (Operator.RelEnv.cons R Operator.RelEnv.empty) ρ₀)
          (Sum.elim x xs)}
      let step₁ : Set (Fin k → A₁) → Set (Fin k → A₁) := fun R ↦
        {ys | (body 0).Realize (fprInterp P A₁)
          (Operator.RelEnv.append (Operator.RelEnv.cons R Operator.RelEnv.empty) ρ₁)
          (Sum.elim y ys)}
      have hcard_sum : Fintype.card (α' ⊕ Fin k) = Fintype.card α' + k := by
        simp [Fintype.card_sum]
      have hiter : ∀ n : ℕ,
          RelRobCompat H hreg v₀ x y
            (Operator.RelEnv.append
              (Operator.RelEnv.cons ((fun R ↦ R ∪ step₀ R)^[n] ∅) Operator.RelEnv.empty) ρ₀)
            (Operator.RelEnv.append
              (Operator.RelEnv.cons ((fun R ↦ R ∪ step₁ R)^[n] ∅) Operator.RelEnv.empty) ρ₁) := by
        intro n
        induction n with
        | zero =>
          refine ⟨fun r xs ys hrob' ↦ ?_, fun r xs τ ↦ ?_, fun r ys τ ↦ ?_⟩
          · cases r with
            | here => exact Iff.rfl
            | there r' => exact hcompat.1 r' xs ys hrob'
          · cases r with
            | here => exact Iff.rfl
            | there r' => exact hcompat.2.1 r' xs τ
          · cases r with
            | here => exact Iff.rfl
            | there r' => exact hcompat.2.2 r' ys τ
        | succ n ihn =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          have hstep_rob : ∀ (xs : Fin k → A₀) (ys : Fin k → A₁),
              RobEquiv H hreg v₀ (Sum.elim x xs) (Sum.elim y ys) →
              (xs ∈ step₀ ((fun R ↦ R ∪ step₀ R)^[n] ∅) ↔
               ys ∈ step₁ ((fun R ↦ R ∪ step₁ R)^[n] ∅)) := fun xs ys hrob' ↦ by
            have hcompat' : RelRobCompat H hreg v₀ (Sum.elim x xs) (Sum.elim y ys)
                (Operator.RelEnv.append
                  (Operator.RelEnv.cons ((fun R ↦ R ∪ step₀ R)^[n] ∅) Operator.RelEnv.empty) ρ₀)
                (Operator.RelEnv.append
                  (Operator.RelEnv.cons ((fun R ↦ R ∪ step₁ R)^[n] ∅) Operator.RelEnv.empty) ρ₁) :=
              relRobCompat_reindex H hreg v₀ Sum.inl rfl rfl ihn
            exact ih 0 (Sum.elim x xs) (Sum.elim y ys) _ _ hrob' hcompat'
              (by simpa [fprBudget, hcard_sum] using hsm)
              (by simpa [fprBudget, hcard_sum] using hinc)
          have hstep_auto0 : ∀ (xs : Fin k → A₀) (τ : CycleShifts p H (tupleEdgeSupp H hreg x)),
              xs ∈ step₀ ((fun R ↦ R ∪ step₀ R)^[n] ∅) ↔
              (fun i ↦ cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v]) (xs i)) ∈
                step₀ ((fun R ↦ R ∪ step₀ R)^[n] ∅) := fun xs τ ↦ by
            let e : A₀ ≃[CFIPLang] A₀ := cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v])
            have hfix : e ∘ Sum.elim x xs = Sum.elim x (fun i ↦ e (xs i)) := by
              funext u
              rcases u with a | i
              · have h0 : ∀ e' ∈ elemEdgeSupp H hreg (x a), τ.1 e' = 0 := fun e' he' ↦
                  τ.2.1 e' ((mem_tupleEdgeSupp H hreg).mpr ⟨a, he'⟩)
                exact shiftElemAt_unique H hreg
                  (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ.1
                    (fun v ↦ by simp [τ.2.2 v]) (x a))
                  (shiftElemAt_self_of_zero H hreg (x a) h0)
              · rfl
            change (body 0).Realize _ _ _ ↔ (body 0).Realize _ _ _
            rw [← hfix]
            exact fprFormula_realize_equiv e (body 0) _ _ (fun r zs ↦ ihn.2.1 r zs τ)
              (Sum.elim x xs)
          have hstep_auto1 : ∀ (ys : Fin k → A₁) (τ : CycleShifts p H (tupleEdgeSupp H hreg y)),
              ys ∈ step₁ ((fun R ↦ R ∪ step₁ R)^[n] ∅) ↔
              (fun i ↦ cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v]) (ys i)) ∈
                step₁ ((fun R ↦ R ∪ step₁ R)^[n] ∅) := fun ys τ ↦ by
            let e : A₁ ≃[CFIPLang] A₁ := cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v])
            have hfix : e ∘ Sum.elim y ys = Sum.elim y (fun i ↦ e (ys i)) := by
              funext u
              rcases u with a | i
              · have h0 : ∀ e' ∈ elemEdgeSupp H hreg (y a), τ.1 e' = 0 := fun e' he' ↦
                  τ.2.1 e' ((mem_tupleEdgeSupp H hreg).mpr ⟨a, he'⟩)
                exact shiftElemAt_unique H hreg
                  (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) τ.1
                    (fun v ↦ by simp [τ.2.2 v]) (y a))
                  (shiftElemAt_self_of_zero H hreg (y a) h0)
              · rfl
            change (body 0).Realize _ _ _ ↔ (body 0).Realize _ _ _
            rw [← hfix]
            exact fprFormula_realize_equiv e (body 0) _ _ (fun r zs ↦ ihn.2.2 r zs τ)
              (Sum.elim y ys)
          refine ⟨fun r xs ys hrob' ↦ ?_, fun r xs τ ↦ ?_, fun r ys τ ↦ ?_⟩
          · cases r with
            | here =>
              exact or_congr (ihn.1 Operator.RelVar.here xs ys hrob') (hstep_rob xs ys hrob')
            | there r' => exact hcompat.1 r' xs ys hrob'
          · cases r with
            | here =>
              exact or_congr (ihn.2.1 Operator.RelVar.here xs τ) (hstep_auto0 xs τ)
            | there r' => exact hcompat.2.1 r' xs τ
          · cases r with
            | here =>
              exact or_congr (ihn.2.2 Operator.RelVar.here ys τ) (hstep_auto1 ys τ)
            | there r' => exact hcompat.2.2 r' ys τ
      let _ : Fintype A₀ := Fintype.ofFinite A₀
      let _ : Fintype A₁ := Fintype.ofFinite A₁
      let N := max (Fintype.card A₀ ^ k) (Fintype.card A₁ ^ k)
      have hfix0 := ifpFixedPoint_eq_iterate (k := k) step₀ (N := N) (by
        have hfeq : Fintype.ofFinite A₀ = ‹Fintype A₀› := Subsingleton.elim _ _
        rw [hfeq]; exact le_max_left _ _)
      have hfix1 := ifpFixedPoint_eq_iterate (k := k) step₁ (N := N) (by
        have hfeq : Fintype.ofFinite A₁ = ‹Fintype A₁› := Subsingleton.elim _ _
        rw [hfeq]; exact le_max_right _ _)
      change (fun i ↦ (args i).realize x) ∈ ifpFixedPoint step₀ ↔
        (fun i ↦ (args i).realize y) ∈ ifpFixedPoint step₁
      rw [hfix0, hfix1]
      have hvar : ∀ i, ∃ a : _, args i = Term.var a := fun i ↦ by
        cases args i with
        | var a => exact ⟨a, rfl⟩
        | func f _ => exact isEmptyElim f
      choose a ha using hvar
      have hts0 : (fun i ↦ (args i).realize x) = x ∘ a := funext fun i ↦ by rw [ha i]; rfl
      have hts1 : (fun i ↦ (args i).realize y) = y ∘ a := funext fun i ↦ by rw [ha i]; rfl
      rw [hts0, hts1]
      refine (hiter N).1 Operator.RelVar.here (x ∘ a) (y ∘ a) ?_
      have h0 : Sum.elim x (x ∘ a) = x ∘ Sum.elim id a := by
        funext u; rcases u with _ | _ <;> rfl
      have h1 : Sum.elim y (y ∘ a) = y ∘ Sum.elim id a := by
        funext u; rcases u with _ | _ <;> rfl
      rw [h0, h1]
      exact robEquiv_reindex H hreg v₀ (Sum.elim id a) hrob
    | rankPred q hq hqp m dims pred =>
      intro _ x y ρ₀ ρ₁ hrob hcompat hsm hinc
      let _ : Fact q.Prime := ⟨hqp⟩
      let _ : Fintype A₀ := Fintype.ofFinite A₀
      let _ : Fintype A₁ := Fintype.ofFinite A₁
      simp only [Operator.Formula.Realize, fprInterp_rankPred]
      have hpq : p ≠ q := fun hEq ↦ hp (hEq ▸ hq)
      classical
      obtain ⟨ζ, hpow, _, hord⟩ := exists_primitiveRoot_zmodSplitField (p := p) (q := q) hpq
      let K := ZModSplitField p q
      let emb : ZMod q →+* K := algebraMap (ZMod q) K
      let X := tupleEdgeSupp H hreg x
      obtain ⟨hsuppY, vstar, σ₀, hgiant0, hnotinc0, hdiv0, hshift0⟩ := hrob
      let Gx := CycleShifts p H X
      let _ : Fintype Gx := Fintype.ofFinite Gx
      have hcardGx : (Fintype.card Gx : K) ≠ 0 := by
        have h1 := exists_primitiveRoot_zmodSplitField (p := p) (q := q) hpq
        have _ := h1
        have hp' : p.Prime := Fact.out
        let b := Module.Basis.ofVectorSpace (ZMod p) Gx
        let ι := Module.Basis.ofVectorSpaceIndex (ZMod p) Gx
        have hfin_ι : Finite ι := Finite.of_injective (fun i : ι ↦ b i)
          fun _ _ h ↦ b.linearIndependent.injective h
        let _ : Fintype ι := Fintype.ofFinite ι
        have hcard : Fintype.card Gx = p ^ Fintype.card ι := by
          rw [Fintype.card_congr b.equivFun.toEquiv, Fintype.card_fun, ZMod.card p]
        rw [hcard, Nat.cast_pow]
        refine pow_ne_zero _ fun h0 ↦ ?_
        have hq0 : ((p : ℕ) : ZMod q) = 0 :=
          (algebraMap (ZMod q) K).injective (by simpa using h0)
        rcases hp'.eq_one_or_self_of_dvd q ((ZMod.natCast_eq_zero_iff p q).mp hq0) with h1 | hEq
        · exact hqp.ne_one h1
        · exact hpq hEq.symm
      -- Equal rank for each matrix `i : Fin m`.
      suffices hrank : ∀ i : Fin m,
          (fprSlotMatrix hqp dims
            (fun s δ xs ↦ (body s).Realize (fprInterp P A₀)
              (Operator.RelEnv.append δ ρ₀) (Sum.elim x xs)) i).rank =
          (fprSlotMatrix hqp dims
            (fun s δ ys ↦ (body s).Realize (fprInterp P A₁)
              (Operator.RelEnv.append δ ρ₁) (Sum.elim y ys)) i).rank by
        exact (congrArg pred (funext hrank)).to_iff
      intro i
      let a := (dims i).1
      let b := (dims i).2
      let M₀ : Matrix (Fin a → A₀) (Fin b → A₀) (ZMod q) :=
        fprSlotMatrix hqp dims
          (fun s δ xs ↦ (body s).Realize (fprInterp P A₀)
            (Operator.RelEnv.append δ ρ₀) (Sum.elim x xs)) i
      let M₁ : Matrix (Fin a → A₁) (Fin b → A₁) (ZMod q) :=
        fprSlotMatrix hqp dims
          (fun s δ ys ↦ (body s).Realize (fprInterp P A₁)
            (Operator.RelEnv.append δ ρ₁) (Sum.elim y ys)) i
      -- Group actions of `Gx` on tuples over `A₀` and `A₁`.
      let act0 (k : ℕ) : FiniteGroupAction Gx (Fin k → A₀) :=
        { act := fun τ u j ↦ cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v]) (u j)
          act_zero := fun u ↦ funext fun j ↦
            shiftElemAt_unique H hreg (shiftElemAt_equiv_apply H hreg 0 _ (u j))
              (shiftElemAt_self_of_zero H hreg (u j) fun _ _ ↦ rfl)
          act_add := fun τ₁ τ₂ u ↦ funext fun j ↦
            shiftElemAt_unique H hreg
              (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) (τ₁ + τ₂).1
                (fun v ↦ by simp [divZMod_add, τ₁.2.2 v, τ₂.2.2 v]) (u j))
              (by
                have htr := shiftElemAt_trans H hreg
                  (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ₂.1
                    (fun v ↦ by simp [τ₂.2.2 v]) (u j))
                  (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ₁.1
                    (fun v ↦ by simp [τ₁.2.2 v]) _)
                change shiftElemAt H hreg (τ₁.1 + τ₂.1) (u j) _
                rw [add_comm]
                exact htr) }
      let act1 (k : ℕ) : FiniteGroupAction Gx (Fin k → A₁) :=
        { act := fun τ u j ↦ cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v]) (u j)
          act_zero := fun u ↦ funext fun j ↦
            shiftElemAt_unique H hreg (shiftElemAt_equiv_apply H hreg 0 _ (u j))
              (shiftElemAt_self_of_zero H hreg (u j) fun _ _ ↦ rfl)
          act_add := fun τ₁ τ₂ u ↦ funext fun j ↦
            shiftElemAt_unique H hreg
              (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) (τ₁ + τ₂).1
                (fun v ↦ by simp [divZMod_add, τ₁.2.2 v, τ₂.2.2 v]) (u j))
              (by
                have htr := shiftElemAt_trans H hreg
                  (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) τ₂.1
                    (fun v ↦ by simp [τ₂.2.2 v]) (u j))
                  (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) τ₁.1
                    (fun v ↦ by simp [τ₁.2.2 v]) _)
                change shiftElemAt H hreg (τ₁.1 + τ₂.1) (u j) _
                rw [add_comm]
                exact htr) }
      have hs_lt : ∀ c₀ : Fin q, i.1 * q + c₀.1 < m * q := fun c₀ ↦
        lt_of_lt_of_le (by have := c₀.2; rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right q i.2)
      have hi_div : ∀ c₀ : Fin q,
          (⟨(i.1 * q + c₀.1) / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ hs_lt c₀)⟩ : Fin m) = i :=
        fun c₀ ↦ Fin.ext (by
          dsimp only; rw [mul_comm, Nat.mul_add_div hqp.pos, Nat.div_eq_of_lt c₀.2, add_zero])
      -- `Gx`-invariance of `M₀` and `M₁`.
      have hM₀_inv : ∀ (τ : Gx) (u : Fin a → A₀) (w : Fin b → A₀),
          M₀ ((act0 a).act τ u) ((act0 b).act τ w) = M₀ u w := by
        intro τ u w
        let e : A₀ ≃[CFIPLang] A₀ := cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v])
        simp only [M₀, fprSlotMatrix_apply]
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        have hfix : ∀ (s : Fin (m * q))
            (hi : (⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩ : Fin m) = i),
            e ∘ (Sum.elim x fun t ↦ Fin.append u w
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t)) =
            Sum.elim x fun t ↦ Fin.append ((act0 a).act τ u) ((act0 b).act τ w)
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t) := by
          intro s hi
          funext z
          rcases z with idx | t
          · have h0 : ∀ e' ∈ elemEdgeSupp H hreg (x idx), τ.1 e' = 0 := fun e' he' ↦
              τ.2.1 e' ((mem_tupleEdgeSupp H hreg).mpr ⟨idx, he'⟩)
            exact shiftElemAt_unique H hreg
              (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ.1
                (fun v ↦ by simp [τ.2.2 v]) (x idx))
              (shiftElemAt_self_of_zero H hreg (x idx) h0)
          · simp only [Function.comp_apply, Sum.elim_inr]
            generalize Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t = t'
            refine Fin.addCases (m := a) (n := b) (fun r ↦ ?_) (fun r ↦ ?_) t'
            · simp [Fin.append_left, act0, e]
            · simp [Fin.append_right, act0, e]
        have hiff := fprFormula_realize_equiv e (body ⟨i.1 * q + c₀.1, hs_lt c₀⟩)
          (Operator.RelEnv.append Operator.RelEnv.empty ρ₀)
          (Operator.RelEnv.append Operator.RelEnv.empty ρ₀)
          (fun r zs ↦ hcompat.2.1 r zs τ)
          (Sum.elim x fun t ↦ Fin.append u w
            (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) (hi_div c₀)) t))
        rw [hfix ⟨i.1 * q + c₀.1, hs_lt c₀⟩ (hi_div c₀)] at hiff
        exact if_congr hiff.symm rfl rfl
      have hM₁_inv : ∀ (τ : Gx) (u : Fin a → A₁) (w : Fin b → A₁),
          M₁ ((act1 a).act τ u) ((act1 b).act τ w) = M₁ u w := by
        intro τ u w
        let e : A₁ ≃[CFIPLang] A₁ := cfiPShiftEquiv p H hreg τ.1 (fun v ↦ by simp [τ.2.2 v])
        simp only [M₁, fprSlotMatrix_apply]
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        have hfix : ∀ (s : Fin (m * q))
            (hi : (⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩ : Fin m) = i),
            e ∘ (Sum.elim y fun t ↦ Fin.append u w
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t)) =
            Sum.elim y fun t ↦ Fin.append ((act1 a).act τ u) ((act1 b).act τ w)
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t) := by
          intro s hi
          funext z
          rcases z with idx | t
          · have h0 : ∀ e' ∈ elemEdgeSupp H hreg (y idx), τ.1 e' = 0 := fun e' he' ↦
              τ.2.1 e' (by
                dsimp only [X]; rw [← hsuppY]
                exact (mem_tupleEdgeSupp H hreg).mpr ⟨idx, he'⟩)
            exact shiftElemAt_unique H hreg
              (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) τ.1
                (fun v ↦ by simp [τ.2.2 v]) (y idx))
              (shiftElemAt_self_of_zero H hreg (y idx) h0)
          · simp only [Function.comp_apply, Sum.elim_inr]
            generalize Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t = t'
            refine Fin.addCases (m := a) (n := b) (fun r ↦ ?_) (fun r ↦ ?_) t'
            · simp [Fin.append_left, act1, e]
            · simp [Fin.append_right, act1, e]
        have hiff := fprFormula_realize_equiv e (body ⟨i.1 * q + c₀.1, hs_lt c₀⟩)
          (Operator.RelEnv.append Operator.RelEnv.empty ρ₁)
          (Operator.RelEnv.append Operator.RelEnv.empty ρ₁)
          (fun r zs ↦ hcompat.2.2 r zs
            ⟨τ.1, fun e' he' ↦ τ.2.1 e' (by dsimp only [X]; rwa [← hsuppY]), τ.2.2⟩)
          (Sum.elim y fun t ↦ Fin.append u w
            (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) (hi_div c₀)) t))
        rw [hfix ⟨i.1 * q + c₀.1, hs_lt c₀⟩ (hi_div c₀)] at hiff
        exact if_congr hiff.symm rfl rfl
      -- Matrix entries match under `RobEquiv` (by `ih` on `body s`).
      have hM_rob : ∀ (u : Fin a → A₀) (w : Fin b → A₀) (u' : Fin a → A₁) (w' : Fin b → A₁),
          RobEquiv H hreg v₀ (Sum.elim x (Fin.append u w)) (Sum.elim y (Fin.append u' w')) →
          M₀ u w = M₁ u' w' := by
        intro u w u' w' hrob_uw
        simp only [M₀, M₁, fprSlotMatrix_apply]
        refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
        let s : Fin (m * q) := ⟨i.1 * q + c₀.1, hs_lt c₀⟩
        have hi : (⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩ : Fin m) = i := hi_div c₀
        have hcast : ∀ (lam : V → ZMod p) (p0 : α' → CFIPCarrier p H hreg lam)
            (u0 : Fin a → CFIPCarrier p H hreg lam) (w0 : Fin b → CFIPCarrier p H hreg lam),
            (Sum.elim p0 fun t ↦ Fin.append u0 w0
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t)) =
            Sum.elim p0 (Fin.append u0 w0) ∘
              Sum.map id (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi)) := by
          intro _ _ _ _; funext z; rcases z with _ | _ <;> rfl
        have hrob_s : RobEquiv H hreg v₀
            (Sum.elim x fun t ↦ Fin.append u w
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t))
            (Sum.elim y fun t ↦ Fin.append u' w'
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t)) := by
          rw [hcast 0 x u w, hcast lam₁ y u' w']
          exact robEquiv_reindex H hreg v₀ _ hrob_uw
        have hcompat_s : RelRobCompat H hreg v₀
            (Sum.elim x fun t ↦ Fin.append u w
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t))
            (Sum.elim y fun t ↦ Fin.append u' w'
              (Fin.cast (congrArg (fun k : Fin m ↦ (dims k).1 + (dims k).2) hi) t))
            (Operator.RelEnv.append Operator.RelEnv.empty ρ₀)
            (Operator.RelEnv.append Operator.RelEnv.empty ρ₁) :=
          relRobCompat_reindex H hreg v₀ Sum.inl rfl rfl hcompat
        let sIdx : Fin m := ⟨s.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s.2)⟩
        have hb_le : fprBudget (body s) (Fintype.card (α' ⊕ Fin
            ((fprShape P (FPROp.rankPred q hq hqp m dims pred)).binder s).vars)) ≤
            fprBudget (Operator.Formula.op (FPROp.rankPred q hq hqp m dims pred) body args)
              (Fintype.card α') := by
          change fprBudget (body s) (Fintype.card (α' ⊕ Fin ((dims sIdx).1 + (dims sIdx).2))) ≤ _
          have hcs : Fintype.card (α' ⊕ Fin ((dims sIdx).1 + (dims sIdx).2)) =
              Fintype.card α' + ((dims sIdx).1 + (dims sIdx).2) := by simp [Fintype.card_sum]
          rw [hcs]
          exact le_trans (Finset.le_sup (f := fun s' : Fin (m * q) ↦
            fprBudget (body s') (Fintype.card α' +
              ((dims ⟨s'.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s'.2)⟩).1 +
               (dims ⟨s'.1 / q, Nat.div_lt_of_lt_mul (mul_comm m q ▸ s'.2)⟩).2)))
            (Finset.mem_univ s)) (le_max_left _ _)
        have hiff := ih s _ _ (Operator.RelEnv.append Operator.RelEnv.empty ρ₀)
          (Operator.RelEnv.append Operator.RelEnv.empty ρ₁) hrob_s hcompat_s
          (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hc) hsm)
          (by omega)
        exact if_congr hiff rfl rfl
      -- Apply the splitting-field character-eigenspace intertwiner theorem.
      refine matrix_rank_eq_of_char_intertwiner hpq hpow hord (act0 a) (act0 b) (act1 a) (act1 b)
        M₀ M₁ hM₀_inv hM₁_inv fun χ hne ↦ ?_
      -- Step 1: Extract a small edge support `Y` (`|Y| ≤ 3 * a`) on which `χ` vanishes on `X ∪ Y`.
      have hY_ex : ∃ Y : Finset G.edgeSet, Y.card ≤ 3 * a ∧
          ∀ τ : Gx, (∀ e ∈ X ∪ Y, τ.1 e = 0) → χ τ = 0 := by
        rcases hne with ⟨u₀, hu₀⟩ | ⟨u₁, hu₁⟩
        · refine ⟨tupleEdgeSupp H hreg u₀, by simpa using card_tupleEdgeSupp_le H hreg u₀,
            fun τ hτ ↦ ?_⟩
          have hfix : (act0 a).act τ u₀ = u₀ := funext fun j ↦
            shiftElemAt_unique H hreg (shiftElemAt_equiv_apply H hreg τ.1 _ (u₀ j))
              (shiftElemAt_self_of_zero H hreg (u₀ j) fun e he ↦
                hτ e (by
                  rw [Finset.mem_union]
                  exact Or.inr ((mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩)))
          have hsmul : charVal ζ (χ τ) • charProj ζ (act0 a) χ (Pi.single u₀ (1 : K)) =
              charProj ζ (act0 a) χ (Pi.single u₀ (1 : K)) := by
            have hc1 := LinearMap.congr_fun
              (charProj_comp_permLin hpow (act0 a) χ τ) (Pi.single u₀ (1 : K))
            simp only [LinearMap.comp_apply, permLin_single, hfix] at hc1
            exact hc1.symm
          have h1 : (charVal ζ (χ τ) - 1) • charProj ζ (act0 a) χ (Pi.single u₀ (1 : K)) = 0 := by
            rw [sub_smul, one_smul, hsmul, sub_self]
          have hval1 : charVal ζ (χ τ) = 1 :=
            sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hu₀)
          by_contra hne0
          exact charVal_ne_one hord hne0 hval1
        · refine ⟨tupleEdgeSupp H hreg u₁, by simpa using card_tupleEdgeSupp_le H hreg u₁,
            fun τ hτ ↦ ?_⟩
          have hfix : (act1 a).act τ u₁ = u₁ := funext fun j ↦
            shiftElemAt_unique H hreg (shiftElemAt_equiv_apply H hreg τ.1 _ (u₁ j))
              (shiftElemAt_self_of_zero H hreg (u₁ j) fun e he ↦
                hτ e (by
                  rw [Finset.mem_union]
                  exact Or.inr ((mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩)))
          have hsmul : charVal ζ (χ τ) • charProj ζ (act1 a) χ (Pi.single u₁ (1 : K)) =
              charProj ζ (act1 a) χ (Pi.single u₁ (1 : K)) := by
            have hc1 := LinearMap.congr_fun
              (charProj_comp_permLin hpow (act1 a) χ τ) (Pi.single u₁ (1 : K))
            simp only [LinearMap.comp_apply, permLin_single, hfix] at hc1
            exact hc1.symm
          have h1 : (charVal ζ (χ τ) - 1) • charProj ζ (act1 a) χ (Pi.single u₁ (1 : K)) = 0 := by
            rw [sub_smul, one_smul, hsmul, sub_self]
          have hval1 : charVal ζ (χ τ) = 1 :=
            sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hu₁)
          by_contra hne0
          exact charVal_ne_one hord hne0 hval1
      obtain ⟨Y, hYcard, hYvan⟩ := hY_ex
      let X' := X ∪ Y
      obtain ⟨χtilde, hχ_ext, hχ_zero⟩ :=
        exists_char_extension H X X' Finset.subset_union_left χ hYvan
      -- Cardinality helper: any `Z` with `|Z| ≤ |X'| + 3 * (a + b)` leaves a giant component.
      have hab_sup : a + b ≤ Finset.univ.sup (fun i' : Fin m ↦ (dims i').1 + (dims i').2) :=
        Finset.le_sup (f := fun i' : Fin m ↦ (dims i').1 + (dims i').2) (Finset.mem_univ i)
      have hb_rank : Fintype.card α' + 2 * (a + b) + 1 ≤
          fprBudget (Operator.Formula.op (FPROp.rankPred q hq hqp m dims pred) body args)
            (Fintype.card α') :=
        le_trans (by omega) (le_max_right _ _)
      have hX_le : X.card ≤ 3 * Fintype.card α' := card_tupleEdgeSupp_le H hreg x
      have hX'_le : X'.card ≤ 3 * Fintype.card α' + 3 * a :=
        (Finset.card_union_le X Y).trans (by omega)
      have hsmall_of : ∀ Z : Finset G.edgeSet, Z.card ≤ 3 * (Fintype.card α' + 2 * (a + b)) →
          c * (Z.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) ∧
          2 * Z.card < Fintype.card V / 3 := fun Z hZ ↦
        ⟨lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : _ ≤ _)) hc) hsm,
         by omega⟩
      have hsmallX : c * (X.card : ℝ) < ((Fintype.card V / 3 : ℕ) : ℝ) :=
        (hsmall_of X (by omega)).1
      -- Step 2: Construct `T_k : (Fin k → A₀) → (Fin k → A₁) → K` for any `k ≤ a + b`.
      have hshift_tuple : ∀ (k : ℕ) (hk : k ≤ a + b) (u : Fin k → A₀)
          (Z : Finset G.edgeSet) (hZ : X' ∪ tupleEdgeSupp H hreg u ⊆ Z)
          (hZcard : Z.card ≤ 3 * (Fintype.card α' + 2 * (a + b))),
          ∃ (w : V) (P : (delGraph G X).Walk vstar w) (u₁ : Fin k → A₁),
            InGiant G Z w ∧ w ∉ incidentVerts Z ∧
            (∀ j : Fin k, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P) (u₁ j) (u j)) := by
        intro k hk u Z hZ hZcard
        obtain ⟨hsmZ, hincZ⟩ := hsmall_of Z hZcard
        obtain ⟨w, hwZ, hwX, hwnotinc⟩ := exists_fresh_giant h2 hclosed hsmZ hsmallX hincZ
        have hreach : (delGraph G X).Reachable vstar w :=
          reachable_of_inGiant h2 hclosed hsmallX hgiant0 hwX
        let P := hreach.some
        let σP : G.edgeSet → ZMod p := σ₀ - walkFlowZMod p H P
        have hdivP : ∀ v : V, lam₁ v + divZMod p H σP v = if v = w then 1 else 0 := fun v ↦ by
          simp only [σP, divZMod_sub, divZMod_walkFlowZMod]
          have h1 := hdiv0 v
          have : lam₁ v + (divZMod p H σ₀ v -
              ((if v = vstar then 1 else 0) - (if v = w then 1 else 0))) =
              (lam₁ v + divZMod p H σ₀ v) - (if v = vstar then 1 else 0) +
                (if v = w then 1 else 0) := by ring
          rw [this, h1, sub_self, zero_add]
        have hex_u : ∀ j : Fin k, ∃ z : A₁, shiftElemAt H hreg σP z (u j) := fun j ↦ by
          obtain ⟨z, hz⟩ := shiftElemAt_exists H hreg (lam₂ := lam₁) (-σP) (u j) fun v hv ↦ by
            have hvZ : v ∈ incidentVerts Z := by
              obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hv
              exact mem_incidentVerts.mpr ⟨e, hZ (Finset.mem_union_right _
                ((mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩)), hve⟩
            have hvw : v ≠ w := fun hEq ↦ hwnotinc (hEq ▸ hvZ)
            have h1 := hdivP v
            simp only [hvw, ↓reduceIte] at h1
            simp only [Pi.zero_apply, zero_add, divZMod_neg]
            exact (eq_neg_of_add_eq_zero_left h1).symm
          exact ⟨z, by simpa using shiftElemAt_symm H hreg hz⟩
        choose u₁ hu₁ using hex_u
        exact ⟨w, P, u₁, hwZ, hwnotinc, hu₁⟩
      -- Independence of `(w, P)` for `charVal ζ (χtilde (walkFlowZMod P)) • charProj χ (δ_{u₁})`.
      have hindep : ∀ (k : ℕ) (u : Fin k → A₀)
          (w₁ w₂ : V) (P₁ : (delGraph G X).Walk vstar w₁) (P₂ : (delGraph G X).Walk vstar w₂)
          (u₁ u₂ : Fin k → A₁),
          InGiant G (X' ∪ tupleEdgeSupp H hreg u) w₁ →
          InGiant G (X' ∪ tupleEdgeSupp H hreg u) w₂ →
          k ≤ a + b →
          (∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P₁) (u₁ j) (u j)) →
          (∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P₂) (u₂ j) (u j)) →
          charVal ζ (-χtilde (walkFlowZMod p H P₁)) • charProj ζ (act1 k) χ (Pi.single u₁ (1 : K)) =
          charVal ζ (-χtilde (walkFlowZMod p H P₂)) •
            charProj ζ (act1 k) χ (Pi.single u₂ (1 : K)) := by
        intro k u w₁ w₂ P₁ P₂ u₁ u₂ hw₁ hw₂ hk hu₁ hu₂
        let Z := X' ∪ tupleEdgeSupp H hreg u
        have hZcard : Z.card ≤ 3 * (Fintype.card α' + 2 * (a + b)) := by
          dsimp only [Z]
          have h1 := Finset.card_union_le X' (tupleEdgeSupp H hreg u)
          have h2' : (tupleEdgeSupp H hreg u).card ≤ 3 * k := by
            simpa using card_tupleEdgeSupp_le H hreg u
          omega
        have hQreach : (delGraph G Z).Reachable w₁ w₂ :=
          reachable_of_inGiant h2 hclosed (hsmall_of Z hZcard).1 hw₁ hw₂
        let Q := hQreach.some
        let τvec : G.edgeSet → ZMod p :=
          walkFlowZMod p H P₁ + walkFlowZMod p H Q - walkFlowZMod p H P₂
        have hτX : ∀ e ∈ X, τvec e = 0 := fun e he ↦ by
          simp only [τvec, Pi.sub_apply, Pi.add_apply,
            walkFlowZMod_eq_zero_of_mem p H P₁ he,
            walkFlowZMod_eq_zero_of_mem p H P₂ he,
            walkFlowZMod_eq_zero_of_mem p H Q
              (Finset.mem_union_left _ (Finset.mem_union_left _ he)),
            add_zero, sub_zero]
        have hτdiv : ∀ v : V, divZMod p H τvec v = 0 := fun v ↦ by
          simp only [τvec, divZMod_sub, divZMod_add, divZMod_walkFlowZMod]
          ring
        let τ : Gx := ⟨τvec, hτX, hτdiv⟩
        have hu_act : (act1 k).act (-τ) u₁ = u₂ := funext fun j ↦ by
          have h1 := hu₁ j
          have h2s := shiftElemAt_symm H hreg (hu₂ j)
          have hQ0 : ∀ e ∈ elemEdgeSupp H hreg (u j), (-walkFlowZMod p H Q) e = 0 := fun e he ↦ by
            simp [walkFlowZMod_eq_zero_of_mem p H Q (Finset.mem_union_right _
              ((mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩))]
          have hQself := shiftElemAt_self_of_zero H hreg (u j) hQ0
          have hcomp := shiftElemAt_trans H hreg (shiftElemAt_trans H hreg h1 hQself) h2s
          have hτeq : (σ₀ - walkFlowZMod p H P₁) + (-walkFlowZMod p H Q) +
              -(σ₀ - walkFlowZMod p H P₂) = -τvec := by
            funext e; simp [τvec]; ring
          rw [hτeq] at hcomp
          exact shiftElemAt_unique H hreg
            (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) (-τ).1
              (fun v ↦ by simp [divZMod_neg, τ.2.2 v]) (u₁ j))
            hcomp
        have hχτ : χ τ = χtilde (walkFlowZMod p H P₁) - χtilde (walkFlowZMod p H P₂) := by
          rw [← hχ_ext τ]
          simp only [τ, τvec, map_sub, map_add]
          rw [hχ_zero (walkFlowZMod p H Q) fun e he ↦
            walkFlowZMod_eq_zero_of_mem p H Q (Finset.mem_union_left _ he), add_zero]
        have hproj_eq : charProj ζ (act1 k) χ (Pi.single u₂ (1 : K)) =
            charVal ζ (-χ τ) • charProj ζ (act1 k) χ (Pi.single u₁ (1 : K)) := by
          rw [← hu_act, ← permLin_single]
          simpa [map_neg] using
            LinearMap.congr_fun (charProj_comp_permLin hpow (act1 k) χ (-τ)) (Pi.single u₁ (1 : K))
        rw [hproj_eq, smul_smul, ← charVal_add hpow, hχτ]
        congr 2
        ring
      -- Define linear intertwiners `mkT k hk : (Fin k → A₀) →ₗ[K] (Fin k → A₁)` and inverses.
      let hexT (k : ℕ) (hk : k ≤ a + b) (u : Fin k → A₀) :=
        hshift_tuple k hk u (X' ∪ tupleEdgeSupp H hreg u) Subset.rfl (by
          have := Finset.card_union_le X' (tupleEdgeSupp H hreg u)
          have := Fintype.card_fin k; have := card_tupleEdgeSupp_le H hreg u; omega)
      let mkT (k : ℕ) (hk : k ≤ a + b) : ((Fin k → A₀) → K) →ₗ[K] ((Fin k → A₁) → K) :=
        (Pi.basisFun K (Fin k → A₀)).constr K fun u ↦
          charVal ζ (-χtilde (walkFlowZMod p H (hexT k hk u).choose_spec.choose)) •
            charProj ζ (act1 k) χ (Pi.single (hexT k hk u).choose_spec.choose_spec.choose (1 : K))
      have hmkT_eval : ∀ (k : ℕ) (hk : k ≤ a + b) (u : Fin k → A₀)
          (w : V) (P : (delGraph G X).Walk vstar w) (u₁ : Fin k → A₁),
          InGiant G (X' ∪ tupleEdgeSupp H hreg u) w →
          (∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P) (u₁ j) (u j)) →
          mkT k hk (Pi.single u (1 : K)) =
            charVal ζ (-χtilde (walkFlowZMod p H P)) •
              charProj ζ (act1 k) χ (Pi.single u₁ (1 : K)) := by
        intro k hk u w P u₁ hw hu₁
        have hsingle : Pi.single u (1 : K) = Pi.basisFun K (Fin k → A₀) u := by
          ext u'; simp [Pi.basisFun_apply]
        rw [hsingle, Module.Basis.constr_basis]
        exact hindep k u _ w _ P _ u₁
          (hexT k hk u).choose_spec.choose_spec.choose_spec.1 hw hk
          (hexT k hk u).choose_spec.choose_spec.choose_spec.2.2 hu₁
      -- Symmetric reverse shift tuple lemma for `mkTinv`.
      have hshift_tuple_inv : ∀ (k : ℕ) (hk : k ≤ a + b) (u₁ : Fin k → A₁)
          (Z : Finset G.edgeSet) (hZ : X' ∪ tupleEdgeSupp H hreg u₁ ⊆ Z)
          (hZcard : Z.card ≤ 3 * (Fintype.card α' + 2 * (a + b))),
          ∃ (w : V) (P : (delGraph G X).Walk vstar w) (u₀ : Fin k → A₀),
            InGiant G Z w ∧ w ∉ incidentVerts Z ∧
            (∀ j : Fin k, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P) (u₁ j) (u₀ j)) := by
        intro k hk u₁ Z hZ hZcard
        obtain ⟨hsmZ, hincZ⟩ := hsmall_of Z hZcard
        obtain ⟨w, hwZ, hwX, hwnotinc⟩ := exists_fresh_giant h2 hclosed hsmZ hsmallX hincZ
        have hreach : (delGraph G X).Reachable vstar w :=
          reachable_of_inGiant h2 hclosed hsmallX hgiant0 hwX
        let P := hreach.some
        let σP : G.edgeSet → ZMod p := σ₀ - walkFlowZMod p H P
        have hdivP : ∀ v : V, lam₁ v + divZMod p H σP v = if v = w then 1 else 0 := fun v ↦ by
          simp only [σP, divZMod_sub, divZMod_walkFlowZMod]
          have h1 := hdiv0 v
          have : lam₁ v + (divZMod p H σ₀ v -
              ((if v = vstar then 1 else 0) - (if v = w then 1 else 0))) =
              (lam₁ v + divZMod p H σ₀ v) - (if v = vstar then 1 else 0) +
                (if v = w then 1 else 0) := by ring
          rw [this, h1, sub_self, zero_add]
        have hex_u : ∀ j : Fin k, ∃ z : A₀, shiftElemAt H hreg σP (u₁ j) z := fun j ↦
          shiftElemAt_exists H hreg σP (u₁ j) fun v hv ↦ by
            have hvZ : v ∈ incidentVerts Z := by
              obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hv
              exact mem_incidentVerts.mpr ⟨e, hZ (Finset.mem_union_right _
                ((mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩)), hve⟩
            have hvw : v ≠ w := fun hEq ↦ hwnotinc (hEq ▸ hvZ)
            simpa [hvw] using hdivP v
        choose u₀ hu₀ using hex_u
        exact ⟨w, P, u₀, hwZ, hwnotinc, hu₀⟩
      have hindep_inv : ∀ (k : ℕ) (u₁ : Fin k → A₁)
          (w₁ w₂ : V) (P₁ : (delGraph G X).Walk vstar w₁) (P₂ : (delGraph G X).Walk vstar w₂)
          (u₀ u₀' : Fin k → A₀),
          InGiant G (X' ∪ tupleEdgeSupp H hreg u₁) w₁ →
          InGiant G (X' ∪ tupleEdgeSupp H hreg u₁) w₂ →
          k ≤ a + b →
          (∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P₁) (u₁ j) (u₀ j)) →
          (∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P₂) (u₁ j) (u₀' j)) →
          charVal ζ (χtilde (walkFlowZMod p H P₁)) • charProj ζ (act0 k) χ (Pi.single u₀ (1 : K)) =
          charVal ζ (χtilde (walkFlowZMod p H P₂)) •
            charProj ζ (act0 k) χ (Pi.single u₀' (1 : K)) := by
        intro k u₁ w₁ w₂ P₁ P₂ u₀ u₀' hw₁ hw₂ hk hu₀ hu₀'
        let Z := X' ∪ tupleEdgeSupp H hreg u₁
        have hZcard : Z.card ≤ 3 * (Fintype.card α' + 2 * (a + b)) := by
          dsimp only [Z]
          have h1 := Finset.card_union_le X' (tupleEdgeSupp H hreg u₁)
          have h2' : (tupleEdgeSupp H hreg u₁).card ≤ 3 * k := by
            simpa using card_tupleEdgeSupp_le H hreg u₁
          omega
        have hQreach : (delGraph G Z).Reachable w₁ w₂ :=
          reachable_of_inGiant h2 hclosed (hsmall_of Z hZcard).1 hw₁ hw₂
        let Q := hQreach.some
        let τvec : G.edgeSet → ZMod p :=
          walkFlowZMod p H P₁ + walkFlowZMod p H Q - walkFlowZMod p H P₂
        have hτX : ∀ e ∈ X, τvec e = 0 := fun e he ↦ by
          simp only [τvec, Pi.sub_apply, Pi.add_apply,
            walkFlowZMod_eq_zero_of_mem p H P₁ he,
            walkFlowZMod_eq_zero_of_mem p H P₂ he,
            walkFlowZMod_eq_zero_of_mem p H Q
              (Finset.mem_union_left _ (Finset.mem_union_left _ he)),
            add_zero, sub_zero]
        have hτdiv : ∀ v : V, divZMod p H τvec v = 0 := fun v ↦ by
          simp only [τvec, divZMod_sub, divZMod_add, divZMod_walkFlowZMod]
          ring
        let τ : Gx := ⟨τvec, hτX, hτdiv⟩
        have hu_act : (act0 k).act τ u₀ = u₀' := funext fun j ↦ by
          have h1 := shiftElemAt_symm H hreg (hu₀ j)
          have h2s := hu₀' j
          have hQ0 : ∀ e ∈ elemEdgeSupp H hreg (u₁ j), walkFlowZMod p H Q e = 0 := fun e he ↦
            walkFlowZMod_eq_zero_of_mem p H Q (Finset.mem_union_right _
              ((mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩))
          have hQself := shiftElemAt_self_of_zero H hreg (u₁ j) hQ0
          have hcomp := shiftElemAt_trans H hreg (shiftElemAt_trans H hreg h1 hQself) h2s
          have hτeq : -(σ₀ - walkFlowZMod p H P₁) + walkFlowZMod p H Q +
              (σ₀ - walkFlowZMod p H P₂) = τvec := by
            funext e; simp [τvec]; ring
          rw [hτeq] at hcomp
          exact shiftElemAt_unique H hreg
            (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ.1
              (fun v ↦ by simp [τ.2.2 v]) (u₀ j)) hcomp
        have hχτ : χ τ = χtilde (walkFlowZMod p H P₁) - χtilde (walkFlowZMod p H P₂) := by
          rw [← hχ_ext τ]
          simp only [τ, τvec, map_sub, map_add]
          rw [hχ_zero (walkFlowZMod p H Q) fun e he ↦
            walkFlowZMod_eq_zero_of_mem p H Q (Finset.mem_union_left _ he), add_zero]
        have hproj_eq : charProj ζ (act0 k) χ (Pi.single u₀' (1 : K)) =
            charVal ζ (χ τ) • charProj ζ (act0 k) χ (Pi.single u₀ (1 : K)) := by
          rw [← hu_act, ← permLin_single]
          exact LinearMap.congr_fun (charProj_comp_permLin hpow (act0 k) χ τ) (Pi.single u₀ (1 : K))
        rw [hproj_eq, smul_smul, ← charVal_add hpow, hχτ]
        congr 2
        ring
      let hexTinv (k : ℕ) (hk : k ≤ a + b) (u₁ : Fin k → A₁) :=
        hshift_tuple_inv k hk u₁ (X' ∪ tupleEdgeSupp H hreg u₁) Subset.rfl (by
          have := Finset.card_union_le X' (tupleEdgeSupp H hreg u₁)
          have := Fintype.card_fin k; have := card_tupleEdgeSupp_le H hreg u₁; omega)
      let mkTinv (k : ℕ) (hk : k ≤ a + b) : ((Fin k → A₁) → K) →ₗ[K] ((Fin k → A₀) → K) :=
        (Pi.basisFun K (Fin k → A₁)).constr K fun u₁ ↦
          let h := hexTinv k hk u₁
          charVal ζ (χtilde (walkFlowZMod p H h.choose_spec.choose)) •
            charProj ζ (act0 k) χ (Pi.single h.choose_spec.choose_spec.choose (1 : K))
      have hmkTinv_eval : ∀ (k : ℕ) (hk : k ≤ a + b) (u₁ : Fin k → A₁)
          (w : V) (P : (delGraph G X).Walk vstar w) (u₀ : Fin k → A₀),
          InGiant G (X' ∪ tupleEdgeSupp H hreg u₁) w →
          (∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P) (u₁ j) (u₀ j)) →
          mkTinv k hk (Pi.single u₁ (1 : K)) =
            charVal ζ (χtilde (walkFlowZMod p H P)) •
              charProj ζ (act0 k) χ (Pi.single u₀ (1 : K)) := by
        intro k hk u₁ w P u₀ hw hu₀
        rw [show Pi.single u₁ (1 : K) = Pi.basisFun K (Fin k → A₁) u₁ from
          funext fun u' ↦ by simp [Pi.basisFun_apply], Module.Basis.constr_basis]
        exact hindep_inv k u₁ _ w _ P _ u₀
          (hexTinv k hk u₁).choose_spec.choose_spec.choose_spec.1 hw hk
          (hexTinv k hk u₁).choose_spec.choose_spec.choose_spec.2.2 hu₀
      -- Prove the 6 intertwiner identities!
      have hT_comp_proj : ∀ (k : ℕ) (hk : k ≤ a + b),
          (charProj ζ (act1 k) χ).comp (mkT k hk) = mkT k hk := fun k hk ↦
        (Pi.basisFun K (Fin k → A₀)).ext fun u ↦ by
          have hsingle : Pi.basisFun K (Fin k → A₀) u = Pi.single u (1 : K) := by
            ext u'; simp [Pi.basisFun_apply]
          obtain ⟨w, P, u₁, hw, _, hu₁⟩ := hshift_tuple k hk u (X' ∪ tupleEdgeSupp H hreg u)
            Subset.rfl (by
              have h1 := Finset.card_union_le X' (tupleEdgeSupp H hreg u)
              have h2' : (tupleEdgeSupp H hreg u).card ≤ 3 * k := by
                simpa using card_tupleEdgeSupp_le H hreg u
              omega)
          simp only [LinearMap.comp_apply, hsingle, hmkT_eval k hk u w P u₁ hw hu₁, map_smul]
          congr 1
          have hc := LinearMap.congr_fun
            (charProj_comp_charProj hpow hord hcardGx (act1 k) χ χ) (Pi.single u₁ (1 : K))
          simpa using hc
      have hTinv_comp_proj : ∀ (k : ℕ) (hk : k ≤ a + b),
          (charProj ζ (act0 k) χ).comp (mkTinv k hk) = mkTinv k hk := fun k hk ↦
        (Pi.basisFun K (Fin k → A₁)).ext fun u₁ ↦ by
          have hsingle : Pi.basisFun K (Fin k → A₁) u₁ = Pi.single u₁ (1 : K) := by
            ext u'; simp [Pi.basisFun_apply]
          obtain ⟨w, P, u₀, hw, _, hu₀⟩ := hshift_tuple_inv k hk u₁ (X' ∪ tupleEdgeSupp H hreg u₁)
            Subset.rfl (by
              have h1 := Finset.card_union_le X' (tupleEdgeSupp H hreg u₁)
              have h2' : (tupleEdgeSupp H hreg u₁).card ≤ 3 * k := by
                simpa using card_tupleEdgeSupp_le H hreg u₁
              omega)
          simp only [LinearMap.comp_apply, hsingle, hmkTinv_eval k hk u₁ w P u₀ hw hu₀, map_smul]
          congr 1
          have hc := LinearMap.congr_fun
            (charProj_comp_charProj hpow hord hcardGx (act0 k) χ χ) (Pi.single u₀ (1 : K))
          simpa using hc
      have hTinv_T : ∀ (k : ℕ) (hk : k ≤ a + b),
          (mkTinv k hk).comp (mkT k hk) = charProj ζ (act0 k) χ := fun k hk ↦
        (Pi.basisFun K (Fin k → A₀)).ext fun u ↦ by
          have hsingle : Pi.basisFun K (Fin k → A₀) u = Pi.single u (1 : K) := by
            ext u'; simp [Pi.basisFun_apply]
          obtain ⟨w, P, u₁, hw, _, hu₁⟩ := hshift_tuple k hk u (X' ∪ tupleEdgeSupp H hreg u)
            Subset.rfl (by
              have h1 := Finset.card_union_le X' (tupleEdgeSupp H hreg u)
              have h2' : (tupleEdgeSupp H hreg u).card ≤ 3 * k := by
                simpa using card_tupleEdgeSupp_le H hreg u
              omega)
          have hsupp_u : tupleEdgeSupp H hreg u₁ = tupleEdgeSupp H hreg u := by
            ext e; simp only [mem_tupleEdgeSupp H hreg]
            exact exists_congr fun j ↦ by rw [shiftElemAt_edgeSupp H hreg (hu₁ j)]
          have hchar_decomp : charProj ζ (act1 k) χ (Pi.single u₁ (1 : K)) =
              (Fintype.card Gx : K)⁻¹ •
                ∑ τ : Gx, charVal ζ (-χ τ) • Pi.single ((act1 k).act τ u₁) (1 : K) := by
            ext v
            simp only [charProj_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
              Pi.single_apply]
            congr 1
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            have hiff : (act1 k).act (-τ) v = u₁ ↔ v = (act1 k).act τ u₁ :=
              ⟨fun h ↦ by rw [← h, (act1 k).act_cancel_neg],
               fun h ↦ by rw [h, (act1 k).act_neg_cancel]⟩
            rw [if_congr hiff rfl rfl]
          simp only [LinearMap.comp_apply, hsingle, hmkT_eval k hk u w P u₁ hw hu₁, map_smul,
            hchar_decomp, map_sum]
          have hterm : ∀ τ : Gx, mkTinv k hk (Pi.single ((act1 k).act τ u₁) (1 : K)) =
              charVal ζ (χtilde (walkFlowZMod p H P)) •
                (charVal ζ (χ τ) • charProj ζ (act0 k) χ (Pi.single u (1 : K))) := fun τ ↦ by
            have hsupp_τ : tupleEdgeSupp H hreg ((act1 k).act τ u₁) = tupleEdgeSupp H hreg u := by
              ext e; simp only [mem_tupleEdgeSupp H hreg]
              exact exists_congr fun j ↦ by
                rw [← shiftElemAt_edgeSupp H hreg
                    (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) τ.1
                      (fun v ↦ by simp [τ.2.2 v]) (u₁ j)),
                  shiftElemAt_edgeSupp H hreg (hu₁ j)]
            have hsh_τ : ∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P)
                ((act1 k).act τ u₁ j) ((act0 k).act τ u j) := fun j ↦ by
              have h1 := shiftElemAt_symm H hreg
                (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) τ.1
                  (fun v ↦ by simp [τ.2.2 v]) (u₁ j))
              have h2s := shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ.1
                (fun v ↦ by simp [τ.2.2 v]) (u j)
              have hc := shiftElemAt_trans H hreg (shiftElemAt_trans H hreg h1 (hu₁ j)) h2s
              have heq : -τ.1 + (σ₀ - walkFlowZMod p H P) + τ.1 = σ₀ - walkFlowZMod p H P := by
                funext e; simp
              rwa [heq] at hc
            rw [hmkTinv_eval k hk ((act1 k).act τ u₁) w P ((act0 k).act τ u)
              (hsupp_τ.symm ▸ hw) hsh_τ]
            congr 1
            rw [← permLin_single]
            exact LinearMap.congr_fun
              (charProj_comp_permLin hpow (act0 k) χ τ) (Pi.single u (1 : K))
          simp_rw [hterm, smul_smul]
          have hsum_eq : ∑ τ : Gx, (charVal ζ (-χ τ) *
              (charVal ζ (χtilde (walkFlowZMod p H P)) * charVal ζ (χ τ))) •
              charProj ζ (act0 k) χ (Pi.single u (1 : K)) =
              ((Fintype.card Gx : K) * charVal ζ (χtilde (walkFlowZMod p H P))) •
                charProj ζ (act0 k) χ (Pi.single u (1 : K)) := by
            rw [← Finset.sum_smul]
            congr 1
            have h1 : ∀ τ : Gx, charVal ζ (-χ τ) *
                (charVal ζ (χtilde (walkFlowZMod p H P)) * charVal ζ (χ τ)) =
                charVal ζ (χtilde (walkFlowZMod p H P)) := fun τ ↦ by
              rw [mul_left_comm, charVal_neg_mul hpow, mul_one]
            simp_rw [h1]
            simp
          rw [hsum_eq, smul_smul]
          have hcoeff : charVal ζ (-χtilde (walkFlowZMod p H P)) *
              (Fintype.card Gx : K)⁻¹ *
              ((Fintype.card Gx : K) * charVal ζ (χtilde (walkFlowZMod p H P))) = 1 := by
            rw [mul_assoc, ← mul_assoc (Fintype.card Gx : K)⁻¹,
              inv_mul_cancel₀ hcardGx, one_mul, charVal_neg_mul hpow]
          rw [hcoeff, one_smul]
      have hT_Tinv : ∀ (k : ℕ) (hk : k ≤ a + b),
          (mkT k hk).comp (mkTinv k hk) = charProj ζ (act1 k) χ := fun k hk ↦
        (Pi.basisFun K (Fin k → A₁)).ext fun u₁ ↦ by
          have hsingle : Pi.basisFun K (Fin k → A₁) u₁ = Pi.single u₁ (1 : K) := by
            ext u'; simp [Pi.basisFun_apply]
          obtain ⟨w, P, u₀, hw, _, hu₀⟩ := hshift_tuple_inv k hk u₁ (X' ∪ tupleEdgeSupp H hreg u₁)
            Subset.rfl (by
              have h1 := Finset.card_union_le X' (tupleEdgeSupp H hreg u₁)
              have h2' : (tupleEdgeSupp H hreg u₁).card ≤ 3 * k := by
                simpa using card_tupleEdgeSupp_le H hreg u₁
              omega)
          have hsupp_u : tupleEdgeSupp H hreg u₀ = tupleEdgeSupp H hreg u₁ := by
            ext e; simp only [mem_tupleEdgeSupp H hreg]
            exact exists_congr fun j ↦ by rw [shiftElemAt_edgeSupp H hreg (hu₀ j)]
          have hchar_decomp : charProj ζ (act0 k) χ (Pi.single u₀ (1 : K)) =
              (Fintype.card Gx : K)⁻¹ •
                ∑ τ : Gx, charVal ζ (-χ τ) • Pi.single ((act0 k).act τ u₀) (1 : K) := by
            ext v
            simp only [charProj_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
              Pi.single_apply]
            congr 1
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            have hiff : (act0 k).act (-τ) v = u₀ ↔ v = (act0 k).act τ u₀ :=
              ⟨fun h ↦ by rw [← h, (act0 k).act_cancel_neg],
               fun h ↦ by rw [h, (act0 k).act_neg_cancel]⟩
            rw [if_congr hiff rfl rfl]
          simp only [LinearMap.comp_apply, hsingle, hmkTinv_eval k hk u₁ w P u₀ hw hu₀, map_smul,
            hchar_decomp, map_sum]
          have hterm : ∀ τ : Gx, mkT k hk (Pi.single ((act0 k).act τ u₀) (1 : K)) =
              charVal ζ (-χtilde (walkFlowZMod p H P)) •
                (charVal ζ (χ τ) • charProj ζ (act1 k) χ (Pi.single u₁ (1 : K))) := fun τ ↦ by
            have hsupp_τ : tupleEdgeSupp H hreg ((act0 k).act τ u₀) = tupleEdgeSupp H hreg u₁ := by
              ext e; simp only [mem_tupleEdgeSupp H hreg]
              exact exists_congr fun j ↦ by
                rw [← shiftElemAt_edgeSupp H hreg
                    (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ.1
                      (fun v ↦ by simp [τ.2.2 v]) (u₀ j)),
                  ← shiftElemAt_edgeSupp H hreg (hu₀ j)]
            have hsh_τ : ∀ j, shiftElemAt H hreg (σ₀ - walkFlowZMod p H P)
                ((act1 k).act τ u₁ j) ((act0 k).act τ u₀ j) := fun j ↦ by
              have h1 := shiftElemAt_symm H hreg
                (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) τ.1
                  (fun v ↦ by simp [τ.2.2 v]) (u₁ j))
              have h2s := shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) τ.1
                (fun v ↦ by simp [τ.2.2 v]) (u₀ j)
              have hc := shiftElemAt_trans H hreg (shiftElemAt_trans H hreg h1 (hu₀ j)) h2s
              have heq : -τ.1 + (σ₀ - walkFlowZMod p H P) + τ.1 = σ₀ - walkFlowZMod p H P := by
                funext e; simp
              rwa [heq] at hc
            rw [hmkT_eval k hk ((act0 k).act τ u₀) w P ((act1 k).act τ u₁)
              (hsupp_τ.symm ▸ hw) hsh_τ]
            congr 1
            rw [← permLin_single]
            exact LinearMap.congr_fun
              (charProj_comp_permLin hpow (act1 k) χ τ) (Pi.single u₁ (1 : K))
          simp_rw [hterm, smul_smul]
          have hsum_eq : ∑ τ : Gx, (charVal ζ (-χ τ) *
              (charVal ζ (-χtilde (walkFlowZMod p H P)) * charVal ζ (χ τ))) •
              charProj ζ (act1 k) χ (Pi.single u₁ (1 : K)) =
              ((Fintype.card Gx : K) * charVal ζ (-χtilde (walkFlowZMod p H P))) •
                charProj ζ (act1 k) χ (Pi.single u₁ (1 : K)) := by
            rw [← Finset.sum_smul]
            congr 1
            have h1 : ∀ τ : Gx, charVal ζ (-χ τ) *
                (charVal ζ (-χtilde (walkFlowZMod p H P)) * charVal ζ (χ τ)) =
                charVal ζ (-χtilde (walkFlowZMod p H P)) := fun τ ↦ by
              rw [mul_left_comm, charVal_neg_mul hpow, mul_one]
            simp_rw [h1]
            simp
          rw [hsum_eq, smul_smul]
          have hcoeff : charVal ζ (χtilde (walkFlowZMod p H P)) *
              (Fintype.card Gx : K)⁻¹ *
              ((Fintype.card Gx : K) * charVal ζ (-χtilde (walkFlowZMod p H P))) = 1 := by
            rw [mul_assoc, ← mul_assoc (Fintype.card Gx : K)⁻¹,
              inv_mul_cancel₀ hcardGx, one_mul, charVal_mul_neg hpow]
          rw [hcoeff, one_smul]
      -- Helper: `(charProj (Pi.single u 1)) u' = 0` whenever `tupleEdgeSupp u ≠ tupleEdgeSupp u'`.
      have hproj1_zero_of_ne_supp : ∀ (u₁ u₁' : Fin a → A₁),
          tupleEdgeSupp H hreg u₁ ≠ tupleEdgeSupp H hreg u₁' →
          charProj ζ (act1 a) χ (Pi.single u₁ (1 : K)) u₁' = 0 := by
        intro u₁ u₁' hne
        rw [charProj_apply]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ ↦ ?_)
        have hne' : (act1 a).act (-τ) u₁' ≠ u₁ := fun hEq ↦ hne <| by
          rw [← hEq]
          ext e; simp only [mem_tupleEdgeSupp H hreg]
          exact exists_congr fun j ↦ by
            rw [← shiftElemAt_edgeSupp H hreg
              (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) (-τ).1
                (fun v ↦ by simp [divZMod_neg, τ.2.2 v]) (u₁' j))]
        simp [hne']
      have hproj0_zero_of_ne_supp : ∀ (u₀ u₀' : Fin a → A₀),
          tupleEdgeSupp H hreg u₀ ≠ tupleEdgeSupp H hreg u₀' →
          charProj ζ (act0 a) χ (Pi.single u₀ (1 : K)) u₀' = 0 := by
        intro u₀ u₀' hne
        rw [charProj_apply]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ ↦ ?_)
        have hne' : (act0 a).act (-τ) u₀' ≠ u₀ := fun hEq ↦ hne <| by
          rw [← hEq]
          ext e; simp only [mem_tupleEdgeSupp H hreg]
          exact exists_congr fun j ↦ by
            rw [← shiftElemAt_edgeSupp H hreg
              (shiftElemAt_equiv_apply H hreg (lam₁ := 0) (lam₂ := 0) (-τ).1
                (fun v ↦ by simp [divZMod_neg, τ.2.2 v]) (u₀' j))]
        simp [hne']
      -- Intertwining `TI ∘ M₀ = M₁ ∘ TJ` and `TIinv ∘ M₁ = M₀ ∘ TJinv`!
      have hint01 : (mkT a (Nat.le_add_right a b)).comp (M₀.map emb).mulVecLin =
          (M₁.map emb).mulVecLin.comp (mkT b (Nat.le_add_left b a)) :=
        (Pi.basisFun K (Fin b → A₀)).ext fun v₀' ↦ funext fun u₁' ↦ by
          have hsingle : Pi.basisFun K (Fin b → A₀) v₀' = Pi.single v₀' (1 : K) := by
            ext v'; simp [Pi.basisFun_apply]
          -- Pick a single `(w, P)` avoiding `X' ∪ edgeSupp u₁' ∪ edgeSupp v₀'`.
          let Z := X' ∪ tupleEdgeSupp H hreg u₁' ∪ tupleEdgeSupp H hreg v₀'
          have hZcard : Z.card ≤ 3 * (Fintype.card α' + 2 * (a + b)) := by
            dsimp only [Z]
            have h1 := Finset.card_union_le
              (X' ∪ tupleEdgeSupp H hreg u₁') (tupleEdgeSupp H hreg v₀')
            have h2' := Finset.card_union_le X' (tupleEdgeSupp H hreg u₁')
            have hu : (tupleEdgeSupp H hreg u₁').card ≤ 3 * a := by
              simpa using card_tupleEdgeSupp_le H hreg u₁'
            have hv : (tupleEdgeSupp H hreg v₀').card ≤ 3 * b := by
              simpa using card_tupleEdgeSupp_le H hreg v₀'
            omega
          obtain ⟨w, P, v₁', hwZ, hwnotinc, hv₁'⟩ := hshift_tuple b (Nat.le_add_left b a) v₀' Z
            (Finset.union_subset
              (Finset.subset_union_left.trans Finset.subset_union_left)
              Finset.subset_union_right) hZcard
          have hw_v : InGiant G (X' ∪ tupleEdgeSupp H hreg v₀') w :=
            inGiant_mono (Finset.union_subset
              (Finset.subset_union_left.trans Finset.subset_union_left)
              Finset.subset_union_right) hwZ
          have hw_u1' : InGiant G (X' ∪ tupleEdgeSupp H hreg u₁') w :=
            inGiant_mono Finset.subset_union_left hwZ
          let σP : G.edgeSet → ZMod p := σ₀ - walkFlowZMod p H P
          have hdivP : ∀ v : V, lam₁ v + divZMod p H σP v = if v = w then 1 else 0 := fun v ↦ by
            simp only [σP, divZMod_sub, divZMod_walkFlowZMod]
            have h1 := hdiv0 v
            have : lam₁ v + (divZMod p H σ₀ v -
                ((if v = vstar then 1 else 0) - (if v = w then 1 else 0))) =
                (lam₁ v + divZMod p H σ₀ v) - (if v = vstar then 1 else 0) +
                  (if v = w then 1 else 0) := by ring
            rw [this, h1, sub_self, zero_add]
          -- Evaluate RHS: `(M₁ (TJ δ_{v₀'})) u₁'`.
          have hRHS : ((M₁.map emb).mulVecLin.comp (mkT b (Nat.le_add_left b a)))
              (Pi.basisFun K (Fin b → A₀) v₀') u₁' =
              charVal ζ (-χtilde (walkFlowZMod p H P)) * ((Fintype.card Gx : K)⁻¹ *
                ∑ τ : Gx, charVal ζ (-χ τ) * emb (M₁ u₁' ((act1 b).act τ v₁'))) := by
            simp only [LinearMap.comp_apply, hsingle,
              hmkT_eval b (Nat.le_add_left b a) v₀' w P v₁' hw_v hv₁', map_smul, Pi.smul_apply,
              smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, charProj_apply,
              Pi.single_apply, Matrix.map_apply]
            congr 1
            simp_rw [Finset.mul_sum, mul_left_comm (emb _), ← Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            have h1 : ∀ v' : Fin b → A₁, (if (act1 b).act (-τ) v' = v₁' then (1 : K) else 0) =
                if v' = (act1 b).act τ v₁' then 1 else 0 := fun v' ↦
              if_congr ⟨fun h ↦ by rw [← h, (act1 b).act_cancel_neg],
                fun h ↦ by rw [h, (act1 b).act_neg_cancel]⟩ rfl rfl
            simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq' Finset.univ,
              Finset.mem_univ, ↓reduceIte]
          -- Evaluate LHS: `(TI (M₀ δ_{v₀'})) u₁'`.
          have hLHS : ((mkT a (Nat.le_add_right a b)).comp (M₀.map emb).mulVecLin)
              (Pi.basisFun K (Fin b → A₀) v₀') u₁' =
              ∑ u₀ : Fin a → A₀, emb (M₀ u₀ v₀') * mkT a (Nat.le_add_right a b)
                (Pi.single u₀ (1 : K)) u₁' := by
            have hmv : (M₀.map emb).mulVecLin (Pi.single v₀' (1 : K)) =
                ∑ u₀ : Fin a → A₀, emb (M₀ u₀ v₀') • Pi.single u₀ (1 : K) := by
              ext u₀
              simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
                mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
            simp only [LinearMap.comp_apply, hsingle, hmv, map_sum, map_smul, Finset.sum_apply,
              Pi.smul_apply, smul_eq_mul]
          rw [hLHS, hRHS]
          -- For every `u₀` with `edgeSupp u₀ = edgeSupp u₁'`, `mkT` uses `(w, P)`; otherwise `0`.
          have hpull : ∀ τ : Gx, ∃ u₀ : Fin a → A₀,
              ∀ j : Fin a, shiftElemAt H hreg σP ((act1 a).act (-τ) u₁' j) (u₀ j) := fun τ ↦ by
            have hex : ∀ j : Fin a, ∃ z : A₀,
                shiftElemAt H hreg σP ((act1 a).act (-τ) u₁' j) z := fun j ↦
              shiftElemAt_exists H hreg σP _ fun v hv ↦ by
                have hsupp_j : elemEdgeSupp H hreg ((act1 a).act (-τ) u₁' j) =
                    elemEdgeSupp H hreg (u₁' j) :=
                  (shiftElemAt_edgeSupp H hreg
                    (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) (-τ).1
                      (fun v ↦ by simp [divZMod_neg, τ.2.2 v]) (u₁' j))).symm
                rw [hsupp_j] at hv
                have hvZ : v ∈ incidentVerts Z := by
                  obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hv
                  exact mem_incidentVerts.mpr ⟨e, Finset.mem_union_left _
                    (Finset.mem_union_right _
                      ((mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩)), hve⟩
                have hvw : v ≠ w := fun hEq ↦ hwnotinc (hEq ▸ hvZ)
                simpa [hvw] using hdivP v
            choose u₀ hu₀ using hex
            exact ⟨u₀, hu₀⟩
          choose uPull huPull using hpull
          have hterm_zero : ∀ u₀ : Fin a → A₀,
              tupleEdgeSupp H hreg u₀ ≠ tupleEdgeSupp H hreg u₁' →
              emb (M₀ u₀ v₀') * mkT a (Nat.le_add_right a b) (Pi.single u₀ (1 : K)) u₁' = 0 := by
            intro u₀ hne
            obtain ⟨w', P', u₁, hw', _, hu₁⟩ := hshift_tuple a (Nat.le_add_right a b) u₀
              (X' ∪ tupleEdgeSupp H hreg u₀) Subset.rfl (by
                have h1 := Finset.card_union_le X' (tupleEdgeSupp H hreg u₀)
                have h2' : (tupleEdgeSupp H hreg u₀).card ≤ 3 * a := by
                  simpa using card_tupleEdgeSupp_le H hreg u₀
                omega)
            rw [hmkT_eval a (Nat.le_add_right a b) u₀ w' P' u₁ hw' hu₁]
            have hsupp_eq : tupleEdgeSupp H hreg u₁ = tupleEdgeSupp H hreg u₀ := by
              ext e; simp only [mem_tupleEdgeSupp H hreg]
              exact exists_congr fun j ↦ by rw [shiftElemAt_edgeSupp H hreg (hu₁ j)]
            simp [hproj1_zero_of_ne_supp u₁ u₁' (hsupp_eq.symm ▸ hne)]
          have hterm_same : ∀ u₀ : Fin a → A₀,
              tupleEdgeSupp H hreg u₀ = tupleEdgeSupp H hreg u₁' →
              emb (M₀ u₀ v₀') * mkT a (Nat.le_add_right a b) (Pi.single u₀ (1 : K)) u₁' =
              charVal ζ (-χtilde (walkFlowZMod p H P)) * ((Fintype.card Gx : K)⁻¹ *
                ∑ τ : Gx, if uPull τ = u₀ then charVal ζ (-χ τ) * emb (M₀ u₀ v₀') else 0) := by
            intro u₀ hsupp_eq
            have hex1 : ∀ j : Fin a, ∃ z : A₁, shiftElemAt H hreg σP z (u₀ j) := fun j ↦ by
              obtain ⟨z, hz⟩ := shiftElemAt_exists H hreg (lam₂ := lam₁) (-σP) (u₀ j) fun v hv ↦ by
                have hvZ : v ∈ incidentVerts Z := by
                  obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hv
                  have heZ : e ∈ tupleEdgeSupp H hreg u₁' :=
                    hsupp_eq ▸ (mem_tupleEdgeSupp H hreg).mpr ⟨j, he⟩
                  exact mem_incidentVerts.mpr ⟨e, Finset.mem_union_left _
                    (Finset.mem_union_right _ heZ), hve⟩
                have hvw : v ≠ w := fun hEq ↦ hwnotinc (hEq ▸ hvZ)
                have h1 := hdivP v
                simp only [hvw, ↓reduceIte] at h1
                simp only [Pi.zero_apply, zero_add, divZMod_neg]
                exact (eq_neg_of_add_eq_zero_left h1).symm
              exact ⟨z, by simpa using shiftElemAt_symm H hreg hz⟩
            choose u₁ hu₁ using hex1
            rw [hmkT_eval a (Nat.le_add_right a b) u₀ w P u₁ (hsupp_eq.symm ▸ hw_u1') hu₁]
            simp only [Pi.smul_apply, smul_eq_mul, charProj_apply, Pi.single_apply]
            rw [mul_left_comm (emb (M₀ u₀ v₀')), mul_left_comm (emb (M₀ u₀ v₀')), Finset.mul_sum]
            congr 2
            refine Finset.sum_congr rfl fun τ _ ↦ ?_
            have hiff : (act1 a).act (-τ) u₁' = u₁ ↔ uPull τ = u₀ := by
              constructor
              · intro hEq
                funext j
                exact shiftElemAt_unique H hreg (huPull τ j) (hEq ▸ hu₁ j)
              · intro hEq
                funext j
                exact shiftElemAt_unique H hreg (shiftElemAt_symm H hreg (huPull τ j))
                  (shiftElemAt_symm H hreg (hEq ▸ hu₁ j))
            split_ifs with h1 h2' h2'
            · ring
            · exact absurd (hiff.mp h1) h2'
            · exact absurd (hiff.mpr h2') h1
            · simp
          rw [← Finset.sum_filter_of_ne (p := fun u₀ ↦ tupleEdgeSupp H hreg u₀ =
              tupleEdgeSupp H hreg u₁') (fun u₀ _ hne ↦ by
                by_contra hsupp_ne; exact hne (hterm_zero u₀ hsupp_ne))]
          rw [Finset.sum_congr rfl fun u₀ hu₀ ↦ hterm_same u₀ (Finset.mem_filter.mp hu₀).2]
          rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
          congr 2
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          have hmem_pull : uPull τ ∈ Finset.univ.filter
              (fun u₀ : Fin a → A₀ ↦ tupleEdgeSupp H hreg u₀ = tupleEdgeSupp H hreg u₁') := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            ext e; simp only [mem_tupleEdgeSupp H hreg]
            exact exists_congr fun j ↦ by
              rw [← shiftElemAt_edgeSupp H hreg (huPull τ j),
                ← shiftElemAt_edgeSupp H hreg
                  (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) (-τ).1
                    (fun v ↦ by simp [divZMod_neg, τ.2.2 v]) (u₁' j))]
          rw [Finset.sum_ite_eq _ (uPull τ)]
          simp only [hmem_pull, ↓reduceIte]
          congr 1
          -- Now prove `M₀ (uPull τ) v₀' = M₁ u₁' ((act1 b).act τ v₁')`!
          have hM_eq1 : M₀ (uPull τ) v₀' = M₁ ((act1 a).act (-τ) u₁') v₁' := by
            refine hM_rob (uPull τ) v₀' ((act1 a).act (-τ) u₁') v₁' ?_
            have hshift_all : ∀ z : α' ⊕ Fin (a + b),
                shiftElemAt H hreg σP
                  (Sum.elim y (Fin.append ((act1 a).act (-τ) u₁') v₁') z)
                  (Sum.elim x (Fin.append (uPull τ) v₀') z) := by
              intro z
              rcases z with idx | t
              · have h0 : ∀ e ∈ elemEdgeSupp H hreg (x idx), walkFlowZMod p H P e = 0 := fun e he ↦
                  walkFlowZMod_eq_zero_of_mem p H P ((mem_tupleEdgeSupp H hreg).mpr ⟨idx, he⟩)
                have hself := shiftElemAt_self_of_zero H hreg (σ := -walkFlowZMod p H P) (x idx)
                  fun e he ↦ by simp [h0 e he]
                simpa [σP, sub_eq_add_neg] using shiftElemAt_trans H hreg (hshift0 idx) hself
              · refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) t
                · simp only [Sum.elim_inr, Fin.append_left]; exact huPull τ r
                · simp only [Sum.elim_inr, Fin.append_right]; exact hv₁' r
            have hsub_Z : tupleEdgeSupp H hreg (Sum.elim x (Fin.append (uPull τ) v₀')) ⊆ Z := by
              intro e he
              obtain ⟨z, hez⟩ := (mem_tupleEdgeSupp H hreg).mp he
              rcases z with idx | t
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  ((mem_tupleEdgeSupp H hreg).mpr ⟨idx, hez⟩)))
              · simp only [Sum.elim_inr] at hez
                revert hez
                refine Fin.addCases (fun r hez ↦ ?_) (fun r hez ↦ ?_) t
                · simp only [Fin.append_left] at hez
                  have he' : e ∈ elemEdgeSupp H hreg (u₁' r) := by
                    rw [← shiftElemAt_edgeSupp H hreg (huPull τ r),
                      ← shiftElemAt_edgeSupp H hreg
                        (shiftElemAt_equiv_apply H hreg (lam₁ := lam₁) (lam₂ := lam₁) (-τ).1
                          (fun v ↦ by simp [divZMod_neg, τ.2.2 v]) (u₁' r))] at hez
                    exact hez
                  exact Finset.mem_union_left _ (Finset.mem_union_right _
                    ((mem_tupleEdgeSupp H hreg).mpr ⟨r, he'⟩))
                · simp only [Fin.append_right] at hez
                  exact Finset.mem_union_right _ ((mem_tupleEdgeSupp H hreg).mpr ⟨r, hez⟩)
            refine ⟨?_, w, σP, inGiant_mono hsub_Z hwZ, fun hmem ↦ hwnotinc ?_, hdivP, hshift_all⟩
            · ext e; simp only [mem_tupleEdgeSupp H hreg]
              exact exists_congr fun z ↦ by rw [shiftElemAt_edgeSupp H hreg (hshift_all z)]
            · obtain ⟨e, he, hve⟩ := mem_incidentVerts.mp hmem
              exact mem_incidentVerts.mpr ⟨e, hsub_Z he, hve⟩
          have hM_eq2 : M₁ ((act1 a).act (-τ) u₁') v₁' = M₁ u₁' ((act1 b).act τ v₁') := by
            have h1 := hM₁_inv τ ((act1 a).act (-τ) u₁') v₁'
            rw [(act1 a).act_cancel_neg] at h1
            exact h1.symm
          rw [hM_eq1, hM_eq2]
      have hint10 : (mkTinv a (Nat.le_add_right a b)).comp (M₁.map emb).mulVecLin =
          (M₀.map emb).mulVecLin.comp (mkTinv b (Nat.le_add_left b a)) := by
        have h1 : (mkTinv a (Nat.le_add_right a b)).comp
            ((mkT a (Nat.le_add_right a b)).comp (M₀.map emb).mulVecLin) =
            (mkTinv a (Nat.le_add_right a b)).comp
            ((M₁.map emb).mulVecLin.comp (mkT b (Nat.le_add_left b a))) := by
          rw [hint01]
        have hL : (mkTinv a (Nat.le_add_right a b)).comp
            ((mkT a (Nat.le_add_right a b)).comp (M₀.map emb).mulVecLin) =
            (M₀.map emb).mulVecLin.comp (charProj ζ (act0 b) χ) := by
          rw [← LinearMap.comp_assoc, hTinv_T a (Nat.le_add_right a b),
            ← mulVecLin_comp_charProj ζ (act0 a) (act0 b) (M₀.map emb)
              (fun g r s ↦ by simp [hM₀_inv g r s]) χ]
        have hcomp_right : ∀ (f g : ((Fin b → A₁) → K) →ₗ[K] ((Fin a → A₀) → K)),
            f.comp (mkT b (Nat.le_add_left b a)) = g.comp (mkT b (Nat.le_add_left b a)) →
            f.comp (charProj ζ (act1 b) χ) = g.comp (charProj ζ (act1 b) χ) := fun f g heq ↦ by
          rw [← hT_Tinv b (Nat.le_add_left b a), ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
            heq]
        have hM₁_comm := mulVecLin_comp_charProj ζ (act1 a) (act1 b) (M₁.map emb)
          (fun g r s ↦ by simp [hM₁_inv g r s]) χ
        have hstep1 : ((mkTinv a (Nat.le_add_right a b)).comp (M₁.map emb).mulVecLin).comp
            (charProj ζ (act1 b) χ) =
            ((M₀.map emb).mulVecLin.comp (mkTinv b (Nat.le_add_left b a))).comp
            (charProj ζ (act1 b) χ) := by
          refine hcomp_right _ _ ?_
          rw [LinearMap.comp_assoc, ← h1, hL, LinearMap.comp_assoc,
            hTinv_T b (Nat.le_add_left b a)]
        have hTinv_eq : (mkTinv a (Nat.le_add_right a b)).comp (charProj ζ (act1 a) χ) =
            mkTinv a (Nat.le_add_right a b) := by
          rw [← hT_Tinv a (Nat.le_add_right a b), ← LinearMap.comp_assoc,
            hTinv_T a (Nat.le_add_right a b), hTinv_comp_proj a (Nat.le_add_right a b)]
        have hTinv_eq_b : (mkTinv b (Nat.le_add_left b a)).comp (charProj ζ (act1 b) χ) =
            mkTinv b (Nat.le_add_left b a) := by
          rw [← hT_Tinv b (Nat.le_add_left b a), ← LinearMap.comp_assoc,
            hTinv_T b (Nat.le_add_left b a), hTinv_comp_proj b (Nat.le_add_left b a)]
        rw [LinearMap.comp_assoc, hM₁_comm, ← LinearMap.comp_assoc, hTinv_eq,
          LinearMap.comp_assoc, hTinv_eq_b] at hstep1
        exact hstep1
      exact ⟨mkT a (Nat.le_add_right a b), mkTinv a (Nat.le_add_right a b),
        mkT b (Nat.le_add_left b a), mkTinv b (Nat.le_add_left b a),
        hTinv_T a (Nat.le_add_right a b), hT_Tinv a (Nat.le_add_right a b),
        hT_comp_proj a (Nat.le_add_right a b), hTinv_comp_proj a (Nat.le_add_right a b),
        hint01, hint10⟩

end Indistinguishability

public section

/-! ### Main Inexpressibility Theorem (Grädel–Pakusa 2019, Theorem 3.3 & Lemma 3.18) -/

/-- **Grädel–Pakusa [2019, Theorem 3.3 & Lemma 3.18]**: For every set of primes `P`, every prime
`p ∉ P`, and every arity `r ≥ 3`, the coset-CSP `CSP(ℤ_p^[r])` is not definable in
characteristic-`P` rank logic `FPR_P`. -/
theorem not_fprDefinable_cosetCSP_zmod (P : Set ℕ) {p : ℕ} [Fact p.Prime] (hp : p ∉ P)
    {r : ℕ} (hr : 3 ≤ r) :
    let _ : (CosetLang (Multiplicative (ZMod p)) r).Structure (Multiplicative (ZMod p)) :=
      cosetTemplate (Multiplicative (ZMod p)) r
    ¬ FPRDefinable P (CSPClass (CosetLang (Multiplicative (ZMod p)) r)
      (Multiplicative (ZMod p))) := by
  classical
  have hpp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hpp.ne_zero⟩
  dsimp only
  let _ : (CosetLang (Multiplicative (ZMod p)) r).Structure (Multiplicative (ZMod p)) :=
    cosetTemplate (Multiplicative (ZMod p)) r
  intro hdef
  let I := cfiToCosetInterp P p r
  let K : Set (Bundled.{0} CFIPLang.Structure) :=
    {M | InCSP (CosetLang (Multiplicative (ZMod p)) r) (Multiplicative (ZMod p))
      (I.Model M Empty.elim)}
  have hKdef : FPRDefinable P K :=
    hdef.of_fprInterpretation I (fun M _ ↦ by
      simp only [K, Set.mem_ofPred_eq, mem_cspClass_iff]; rfl)
  obtain ⟨φ, hφ⟩ := fprDefinable_iff.mp hKdef
  obtain ⟨V, _, G, hreg, h2conn, hexp, c₁, c₂, hc₁, _, hcard⟩ := lem_existenceOfExpanders
  have hbd : HasBoundedDegree G 3 := hasBoundedDegree_iff.mpr fun n v ↦ le_of_eq (hreg n v)
  obtain ⟨c, hc_fam⟩ := lem_expanderKeyProperty G h2conn hbd hexp
  obtain ⟨hc_pos, _, hclosed⟩ := isCClosedFamily_iff.mp hc_fam
  -- Choose `n` large enough that `|V n| / 3 > max (3 * c * budget) (6 * budget)`.
  let B := fprBudget φ 0 + 1
  let Nnat : ℕ := Nat.ceil (c * (3 * (B : ℝ))) + 6 * B + 10
  let n : ℕ := 3 * Nnat
  have hVn : 3 * Nnat ≤ Fintype.card (V n) := by
    calc 3 * Nnat ≤ 1 * (3 * Nnat + 1) := by omega
      _ ≤ c₁ * (n + 1) := Nat.mul_le_mul hc₁ le_rfl
      _ ≤ Fintype.card (V n) := (hcard n).1
  have hVn3 : Nnat ≤ Fintype.card (V n) / 3 := by omega
  have _ : Nonempty (V n) := Fintype.card_pos_iff.mp (by omega)
  have hreg_card : ∀ v : V n, (incEdgeFinset (G n) v).card = 3 := fun v ↦ by
    rw [card_incEdgeFinset (G n) v]; exact hreg n v
  have hconn : (G n).Connected :=
    (SimpleGraph.isVertexConnected_iff.mp (h2conn n)).2 (s := ∅) (by simp) |> fun hc0 ↦
      ⟨fun u w ↦ by
        obtain ⟨p⟩ := hc0 ⟨u, by simp⟩ ⟨w, by simp⟩
        exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩⟩
  obtain ⟨H⟩ := exists_graphOrientation (G n)
  obtain ⟨v₀⟩ := hconn.nonempty
  let lam₁ : V n → ZMod p := fun v ↦ if v = v₀ then 1 else 0
  let A₀ := CFIPCarrier p H hreg_card (0 : V n → ZMod p)
  let A₁ := CFIPCarrier p H hreg_card lam₁
  let _ := cfiPStruct p H hreg_card (0 : V n → ZMod p)
  let _ := cfiPStruct p H hreg_card lam₁
  have hrob0 : RobEquiv H hreg_card v₀ (Empty.elim : Empty → A₀) (Empty.elim : Empty → A₁) := by
    have hsupp0 : tupleEdgeSupp H hreg_card (Empty.elim : Empty → A₀) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ h ↦
        Exists.elim ((mem_tupleEdgeSupp H hreg_card).mp h) fun j _ ↦ j.elim
    have hsupp1 : tupleEdgeSupp H hreg_card (Empty.elim : Empty → A₁) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun _ h ↦
        Exists.elim ((mem_tupleEdgeSupp H hreg_card).mp h) fun j _ ↦ j.elim
    have hinc0 : v₀ ∉ incidentVerts (tupleEdgeSupp H hreg_card (Empty.elim : Empty → A₀)) := by
      intro hv; obtain ⟨e, he, _⟩ := mem_incidentVerts.mp hv
      rw [hsupp0] at he; exact Finset.notMem_empty e he
    refine ⟨hsupp1.trans hsupp0.symm, v₀, 0, ?_, hinc0,
      fun _ ↦ by simp [divZMod_zero], fun e ↦ e.elim⟩
    change Fintype.card (V n) / 3 < (delComp (G n) _ v₀).card
    rw [hsupp0]
    have hcomp_univ : delComp (G n) ∅ v₀ = Finset.univ := by
      ext w; simp only [mem_delComp, Finset.mem_univ, iff_true]
      rw [show delGraph (G n) ∅ = G n from (by ext a b; simp [delGraph_adj])]; exact hconn v₀ w
    rw [hcomp_univ, Finset.card_univ]; omega
  have hcompat0 : RelRobCompat H hreg_card v₀ (Empty.elim : Empty → A₀) (Empty.elim : Empty → A₁)
      Operator.RelEnv.empty Operator.RelEnv.empty :=
    ⟨fun r ↦ (nomatch r), fun r ↦ (nomatch r), fun r ↦ (nomatch r)⟩
  have hsm : c * (3 * (fprBudget φ (Fintype.card Empty) : ℝ)) <
      ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by
    have h1 : c * (3 * (fprBudget φ 0 : ℝ)) ≤ c * (3 * (B : ℝ)) := by
      have : (fprBudget φ 0 : ℝ) ≤ (B : ℝ) := by simp [B]
      nlinarith
    have h2' : c * (3 * (B : ℝ)) ≤ (Nat.ceil (c * (3 * (B : ℝ))) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (c * (3 * (B : ℝ))) : ℝ) < (Nnat : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (c * (3 * (B : ℝ))) < Nnat)
    have h4 : (Nnat : ℝ) ≤ ((Fintype.card (V n) / 3 : ℕ) : ℝ) := by exact_mod_cast hVn3
    simpa using lt_of_le_of_lt (h1.trans h2') (lt_of_lt_of_le h3 h4)
  have hinc : 2 * (3 * fprBudget φ (Fintype.card Empty)) < Fintype.card (V n) / 3 := by
    simp only [Fintype.card_empty]
    omega
  have hindist := robEquiv_realize H hreg_card hp (h2conn n) hc_pos.le (hclosed n) v₀ φ
    Empty.elim Empty.elim Operator.RelEnv.empty Operator.RelEnv.empty hrob0 hcompat0 hsm hinc
  have hA0_mem : Bundled.of (c := CFIPLang.Structure) A₀ ∈ K :=
    (inCSP_cfiToCosetInterp_iff P hr H hconn hreg_card 0).mpr (by simp)
  have hA1_not : Bundled.of (c := CFIPLang.Structure) A₁ ∉ K := by
    rw [show (Bundled.of (c := CFIPLang.Structure) A₁ ∈ K) ↔ ∑ v : V n, lam₁ v = 0 from
      inCSP_cfiToCosetInterp_iff P hr H hconn hreg_card lam₁]
    simp [lam₁]
  have h0_sat : φ.Realize A₀ :=
    (@hφ (Bundled.of (c := CFIPLang.Structure) A₀) (show Finite A₀ from inferInstance)).mp hA0_mem
  have h1_sat : φ.Realize A₁ :=
    (fprSentence_realize_iff φ A₁).mpr (hindist.mp ((fprSentence_realize_iff φ A₀).mp h0_sat))
  exact hA1_not ((@hφ (Bundled.of (c := CFIPLang.Structure) A₁)
    (show Finite A₁ from inferInstance)).mpr h1_sat)

end

end Papers.arxiv_2407_09097
