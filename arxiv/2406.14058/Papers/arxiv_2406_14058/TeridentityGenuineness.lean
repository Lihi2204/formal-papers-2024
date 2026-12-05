module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Is Peirce's reduction
   thesis gerrymandered?", arXiv:2406.14058v1, https://arxiv.org/abs/2406.14058v1, DOI:
   https://doi.org/10.2979/csp.2022.a886447. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14058.GeneralIrreducibility
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Nested-Monad PDFs and General Irreducibility of Teridentity on Arbitrary Domains

This module proves the nested-monad Partitioned Disjunctive Form theorem for subdyadic explicated
formulas with an isolated port and deduces the unconditional general irreducibility (genuineness)
of teridentity `I_3` and all higher pluridentities `I_n` (`n ≥ 3`) on arbitrary nontrivial domains
(finite or infinite), formalizing the Correia–Pöschel nested-monad genuineness theorem discussed in
Sections 8 and 9 of Sergiy Koshkin's *"Is Peirce's reduction thesis gerrymandered?"*
(`arXiv:2406.14058v1`):

1. **Nested-monad PDF theorem (`PartitionedFOL.exists_nested_monad_pdf`)**: in any partitioned
   first-order formula `ψ : PartitionedFOL D 1 mR` whose single left free variable occurs at most
   once (`ψ.varOccL 0 ≤ 1`) and whose left cluster has subdyadic injective atoms and at-most-dyadic
   bound variables (`ψ.IsLeftSubdyadicBound`), `ψ` admits a Partitioned Disjunctive Form
   `ψ.eval ![x₀] xR ↔ ∃ i : Fin k, P i x₀ ∧ Q i xR` whose left monads `{P i | i : Fin k}` form an
   implication chain (`(∀ a, P i a → P j a) ∨ (∀ a, P j a → P i a)`).
2. **Unconditional genuineness of teridentity and pluridentities
   (`not_isGenerallyReducibleTo_two_teridentity`, `not_isGenerallyReducibleTo_two_pluridentity`)**:
   on every domain `D` with at least two distinct elements, neither `I_3` nor any `I_n` (`3 ≤ n`)
   is generally reducible to monads and dyads, even on finite domains where `I_n` is disconnected.

## Main declarations

- `Papers.arxiv_2406_14058.PartitionedFOL.exists_nested_monad_pdf`: existence of a Partitioned
  Disjunctive Form with pairwise comparable left monads for subdyadic left-explicated partitioned
  formulas.
- `Papers.arxiv_2406_14058.not_isGenerallyReducibleTo_two_teridentity`: general irreducibility of
  teridentity `I_3` on every nontrivial domain.
- `Papers.arxiv_2406_14058.not_isGenerallyReducibleTo_two_pluridentity`: general irreducibility
  of every pluridentity `I_n` (`3 ≤ n`) on every nontrivial domain.

## Source correspondence

- `main.tex` (`arXiv:2406.14058v1`):
  - Section 8 (`\label{IPRTGen}`, line 369) and Section 9 (`\label{gen}`, lines 382, 391):
    `PartitionedFOL.exists_nested_monad_pdf`, `not_isGenerallyReducibleTo_two_teridentity`,
    `not_isGenerallyReducibleTo_two_pluridentity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_14058

universe u

/-! ### Linearized left-cluster formulas and bound-variable splitting -/

private def diagEnv {D : Type u} {mL : ℕ} (s : D) (xL : Fin mL → D) : Fin (mL + 2) → D :=
  Fin.cons s (Fin.cons s xL)
@[simp] private theorem diagEnv_zero {D : Type u} {mL : ℕ} (s : D) (xL : Fin mL → D) :
    diagEnv s xL 0 = s := rfl
@[simp] private theorem diagEnv_one {D : Type u} {mL : ℕ} (s : D) (xL : Fin mL → D) :
    diagEnv s xL 1 = s := rfl
@[simp] private theorem diagEnv_succ_succ {D : Type u} {mL : ℕ} (s : D) (xL : Fin mL → D)
    (w : Fin mL) : diagEnv s xL w.succ.succ = xL w := rfl
private theorem fin_succ_succ_cases {m : ℕ} (z : Fin (m + 2)) :
    z = 0 ∨ z = 1 ∨ ∃ w : Fin m, z = w.succ.succ :=
  Fin.cases (Or.inl rfl) (Fin.cases (Or.inr (Or.inl rfl)) (fun w ↦ Or.inr (Or.inr ⟨w, rfl⟩))) z

private inductive LinearLeftFOL (D : Type u) : ℕ → ℕ → Type (u + 1)
  | atom0 {mL mR : ℕ} (b : Prop) : LinearLeftFOL D mL mR
  | atom1 {mL mR : ℕ} (M : D → Prop) (u : Fin mL) : LinearLeftFOL D mL mR
  | atom2 {mL mR : ℕ} (K : D → D → Prop) (u v : Fin mL) (hne : u ≠ v) : LinearLeftFOL D mL mR
  | atomR {mL mR k : ℕ} (P : Relation D k) (args : Fin k → Fin mR) : LinearLeftFOL D mL mR
  | not {mL mR : ℕ} (χ : LinearLeftFOL D mL mR) : LinearLeftFOL D mL mR
  | and {mL mR : ℕ} (χ₁ χ₂ : LinearLeftFOL D mL mR) : LinearLeftFOL D mL mR
  | existsR {mL mR : ℕ} (χ : LinearLeftFOL D mL (mR + 1)) : LinearLeftFOL D mL mR
  | existsDiag {mL mR : ℕ} (χ : LinearLeftFOL D (mL + 2) mR) : LinearLeftFOL D mL mR

namespace LinearLeftFOL
variable {D : Type u}

private def eval {mL mR : ℕ} : LinearLeftFOL D mL mR → (Fin mL → D) → (Fin mR → D) → Prop
  | atom0 b, _, _ => b
  | atom1 M u, xL, _ => M (xL u)
  | atom2 K u v _, xL, _ => K (xL u) (xL v)
  | atomR P args, _, xR => P (fun i ↦ xR (args i))
  | not χ, xL, xR => ¬ χ.eval xL xR
  | and χ₁ χ₂, xL, xR => χ₁.eval xL xR ∧ χ₂.eval xL xR
  | existsR χ, xL, xR => ∃ t : D, χ.eval xL (Fin.cons t xR)
  | existsDiag χ, xL, xR => ∃ s : D, χ.eval (diagEnv s xL) xR

private def varOccL {mL mR : ℕ} : LinearLeftFOL D mL mR → Fin mL → ℕ
  | atom0 _, _ | atomR _ _, _ => 0
  | atom1 _ u, w => if u = w then 1 else 0
  | atom2 _ u v _, w => (if u = w then 1 else 0) + (if v = w then 1 else 0)
  | not χ, w | existsR χ, w => χ.varOccL w
  | and χ₁ χ₂, w => χ₁.varOccL w + χ₂.varOccL w
  | existsDiag χ, w => χ.varOccL w.succ.succ

private def IsBoundLinear {mL mR : ℕ} : LinearLeftFOL D mL mR → Prop
  | atom0 _ | atom1 _ _ | atom2 _ _ _ _ | atomR _ _ => True
  | not χ | existsR χ => χ.IsBoundLinear
  | and χ₁ χ₂ => χ₁.IsBoundLinear ∧ χ₂.IsBoundLinear
  | existsDiag χ => χ.varOccL 0 ≤ 1 ∧ χ.varOccL 1 ≤ 1 ∧ χ.IsBoundLinear

private def liftRen {mL mL' : ℕ} (ρ : Fin mL → Fin mL') : Fin (mL + 1) → Fin (mL' + 1) :=
  Fin.cases 0 (fun w ↦ (ρ w).succ)
private theorem liftRen_injective {mL mL' : ℕ} {ρ : Fin mL → Fin mL'}
    (hρ : Function.Injective ρ) : Function.Injective (liftRen ρ) := fun a b hab ↦ by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b', rfl⟩
  exacts [rfl, False.elim (Fin.succ_ne_zero _ hab.symm),
    False.elim (Fin.succ_ne_zero _ hab), congrArg Fin.succ (hρ (Fin.succ_inj.mp hab))]
private theorem liftRen_ne_succ {mL mL' : ℕ} {ρ : Fin mL → Fin mL'} {alt : Fin mL'}
    (halt : ∀ w, ρ w ≠ alt) (w : Fin (mL + 1)) : liftRen ρ w ≠ alt.succ := by
  rcases Fin.eq_zero_or_eq_succ w with rfl | ⟨w', rfl⟩
  exacts [(Fin.succ_ne_zero alt).symm, fun h ↦ halt w' (Fin.succ_inj.mp h)]

private def mapOneVar {mL mL' : ℕ} (ρ : Fin mL → Fin mL') (target : Fin mL) (alt : Fin mL')
    (seen : Bool) (u : Fin mL) : Bool × Fin mL' :=
  if u = target then (true, if seen then alt else ρ target) else (seen, ρ u)
private theorem mapOneVar_val {mL mL' : ℕ} (ρ : Fin mL → Fin mL') (target : Fin mL)
    (alt : Fin mL') (seen : Bool) (u : Fin mL) (env : Fin mL → D) (env' : Fin mL' → D)
    (hρ_env : ∀ w, env' (ρ w) = env w) (halt_env : env' alt = env target) :
    env' (mapOneVar ρ target alt seen u).2 = env u := by
  dsimp only [mapOneVar]; split_ifs with hu <;> simp [halt_env, hρ_env, hu]
private theorem mapOneVar_fst {mL mL' : ℕ} (ρ : Fin mL → Fin mL') (target : Fin mL)
    (alt : Fin mL') (seen : Bool) (u : Fin mL) :
    (mapOneVar ρ target alt seen u).1 = (seen || decide (u = target)) := by
  dsimp only [mapOneVar]; split_ifs with hu <;> simp [hu]
private theorem mapOneVar_ne {mL mL' : ℕ} {ρ : Fin mL → Fin mL'} {target : Fin mL}
    {alt : Fin mL'} (hρ : Function.Injective ρ) (halt : ∀ w, ρ w ≠ alt)
    (seen : Bool) {u v : Fin mL} (hne : u ≠ v) :
    (mapOneVar ρ target alt seen u).2 ≠
      (mapOneVar ρ target alt (mapOneVar ρ target alt seen u).1 v).2 := by
  dsimp only [mapOneVar]; by_cases hu : u = target
  · subst u; simp only [↓reduceIte, hne.symm]
    split_ifs; exacts [fun h ↦ halt v h.symm, fun h ↦ hne (hρ h)]
  · simp only [hu, ↓reduceIte]; by_cases hv : v = target
    · subst v; simp only [↓reduceIte]; split_ifs; exacts [halt u, fun h ↦ hu (hρ h)]
    · simp only [hv, ↓reduceIte]; exact fun h ↦ hne (hρ h)

private def splitFormula {mL mL' mR : ℕ} (ρ : Fin mL → Fin mL') (target : Fin mL)
    (alt : Fin mL') (hρ : Function.Injective ρ) (halt : ∀ w, ρ w ≠ alt)
    (seen : Bool) : LinearLeftFOL D mL mR → Bool × LinearLeftFOL D mL' mR
  | atom0 b => (seen, atom0 b)
  | atom1 M u => let r := mapOneVar ρ target alt seen u; (r.1, atom1 M r.2)
  | atom2 K u v hne =>
    let r₁ := mapOneVar ρ target alt seen u; let r₂ := mapOneVar ρ target alt r₁.1 v
    (r₂.1, atom2 K r₁.2 r₂.2 (mapOneVar_ne hρ halt seen hne))
  | atomR P args => (seen, atomR P args)
  | not χ => let r := splitFormula ρ target alt hρ halt seen χ; (r.1, not r.2)
  | and χ₁ χ₂ =>
    let r₁ := splitFormula ρ target alt hρ halt seen χ₁
    let r₂ := splitFormula ρ target alt hρ halt r₁.1 χ₂
    (r₂.1, and r₁.2 r₂.2)
  | existsR χ => let r := splitFormula ρ target alt hρ halt seen χ; (r.1, existsR r.2)
  | existsDiag χ =>
    let r := splitFormula (liftRen (liftRen ρ)) target.succ.succ alt.succ.succ
      (liftRen_injective (liftRen_injective hρ)) (liftRen_ne_succ (liftRen_ne_succ halt)) seen χ
    (r.1, existsDiag r.2)

private theorem splitFormula_eval {mL mL' mR : ℕ} (ρ : Fin mL → Fin mL') (target : Fin mL)
    (alt : Fin mL') (hρ : Function.Injective ρ) (halt : ∀ w, ρ w ≠ alt) (seen : Bool)
    (χ : LinearLeftFOL D mL mR) (env : Fin mL → D) (env' : Fin mL' → D) (xR : Fin mR → D)
    (hρ_env : ∀ w, env' (ρ w) = env w) (halt_env : env' alt = env target) :
    (splitFormula ρ target alt hρ halt seen χ).2.eval env' xR ↔ χ.eval env xR := by
  induction χ generalizing mL' seen with
  | atom0 _ | atomR _ _ => exact Iff.rfl
  | atom1 M u =>
    dsimp only [splitFormula, eval]; rw [mapOneVar_val ρ target alt seen u env env' hρ_env halt_env]
  | atom2 K u v _ =>
    dsimp only [splitFormula, eval]; rw [mapOneVar_val ρ target alt seen u env env' hρ_env halt_env,
      mapOneVar_val ρ target alt _ v env env' hρ_env halt_env]
  | not _ ih => exact not_congr (ih ρ target alt hρ halt seen env env' xR hρ_env halt_env)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ ρ target alt hρ halt seen env env' xR hρ_env halt_env)
      (ih₂ ρ target alt hρ halt _ env env' xR hρ_env halt_env)
  | existsR _ ih =>
    exact exists_congr fun t ↦ ih ρ target alt hρ halt seen env env' (Fin.cons t xR) hρ_env halt_env
  | existsDiag _ ih =>
    refine exists_congr fun s ↦ ih (liftRen (liftRen ρ)) target.succ.succ alt.succ.succ
      (liftRen_injective (liftRen_injective hρ)) (liftRen_ne_succ (liftRen_ne_succ halt))
      seen (diagEnv s env) (diagEnv s env') xR (fun w ↦ ?_) halt_env
    rcases fin_succ_succ_cases w with rfl | rfl | ⟨w₂, rfl⟩; exacts [rfl, rfl, hρ_env w₂]

private theorem mapOneVar_occ {mL mL' : ℕ} (ρ : Fin mL → Fin mL') (target : Fin mL)
    (alt : Fin mL') (hρ : Function.Injective ρ) (halt : ∀ w, ρ w ≠ alt) (seen : Bool) (u : Fin mL) :
    (if (mapOneVar ρ target alt seen u).2 = ρ target then 1 else 0) =
        (if seen then 0 else if u = target then 1 else 0) ∧
      (if (mapOneVar ρ target alt seen u).2 = alt then 1 else 0) =
        (if seen then (if u = target then 1 else 0) else 0) ∧
      ∀ w : Fin mL, w ≠ target →
        (if (mapOneVar ρ target alt seen u).2 = ρ w then 1 else 0) = (if u = w then 1 else 0) := by
  dsimp only [mapOneVar]; refine ⟨?_, ?_, fun w hw ↦ ?_⟩
  · by_cases hu : u = target; · subst u; cases seen <;> simp [(halt target).symm]
    cases seen <;> simp [hu, hρ.eq_iff]
  · by_cases hu : u = target; · subst u; cases seen <;> simp [halt target]
    cases seen <;> simp [hu, halt u]
  · by_cases hu : u = target; · subst u; cases seen <;> simp [hw.symm, (halt w).symm, hρ.eq_iff]
    simp [hu, hρ.eq_iff]

private theorem splitFormula_occ {mL mL' mR : ℕ} (ρ : Fin mL → Fin mL') (target : Fin mL)
    (alt : Fin mL') (hρ : Function.Injective ρ) (halt : ∀ w, ρ w ≠ alt) (seen : Bool)
    (χ : LinearLeftFOL D mL mR) :
    (splitFormula ρ target alt hρ halt seen χ).1 = (seen || decide (1 ≤ χ.varOccL target)) ∧
      (splitFormula ρ target alt hρ halt seen χ).2.varOccL (ρ target) =
        (if seen then 0 else min 1 (χ.varOccL target)) ∧
      (splitFormula ρ target alt hρ halt seen χ).2.varOccL alt =
        (if seen then χ.varOccL target else χ.varOccL target - 1) ∧
      (∀ w : Fin mL, w ≠ target →
        (splitFormula ρ target alt hρ halt seen χ).2.varOccL (ρ w) = χ.varOccL w) ∧
      (χ.IsBoundLinear → (splitFormula ρ target alt hρ halt seen χ).2.IsBoundLinear) := by
  induction χ generalizing mL' seen with
  | atom0 _ | atomR _ _ => simp only [splitFormula, varOccL, IsBoundLinear]; cases seen <;> simp
  | atom1 M u =>
    simp only [splitFormula, varOccL, IsBoundLinear]
    obtain ⟨ho1, ho2, ho3⟩ := mapOneVar_occ ρ target alt hρ halt seen u
    rw [mapOneVar_fst, ho1, ho2]
    refine ⟨?_, ?_, ?_, ho3, fun _ ↦ trivial⟩ <;>
      (by_cases hu : u = target <;> cases seen <;> simp [hu])
  | atom2 K u v hne =>
    simp only [splitFormula, varOccL, IsBoundLinear]
    let s₁ := (mapOneVar ρ target alt seen u).1
    obtain ⟨hu1, hu2, hu3⟩ := mapOneVar_occ ρ target alt hρ halt seen u
    obtain ⟨hv1, hv2, hv3⟩ := mapOneVar_occ ρ target alt hρ halt s₁ v
    rw [mapOneVar_fst ρ target alt s₁ v, hu1, hv1, hu2, hv2]
    have hs₁ : s₁ = (seen || decide (u = target)) := mapOneVar_fst ρ target alt seen u
    rw [hs₁]; refine ⟨?_, ?_, ?_, fun w hw ↦ by rw [hu3 w hw, hv3 w hw], fun _ ↦ trivial⟩
    · by_cases hu : u = target <;> by_cases hv : v = target <;> cases seen <;> simp [hu, hv]
    · by_cases hu : u = target <;> by_cases hv : v = target
      · exact False.elim (hne (hu.trans hv.symm))
      all_goals cases seen <;> simp [hu, hv]
    · by_cases hu : u = target <;> by_cases hv : v = target
      · exact False.elim (hne (hu.trans hv.symm))
      all_goals cases seen <;> simp [hu, hv]
  | not _ ih | existsR _ ih => exact ih ρ target alt hρ halt seen
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [splitFormula, varOccL, IsBoundLinear]
    obtain ⟨hs₁, ht₁, ha₁, hw₁, hb₁⟩ := ih₁ ρ target alt hρ halt seen
    obtain ⟨hs₂, ht₂, ha₂, hw₂, hb₂⟩ :=
      ih₂ ρ target alt hρ halt (splitFormula ρ target alt hρ halt seen χ₁).1
    refine ⟨?_, ?_, ?_, fun w hw ↦ by rw [hw₁ w hw, hw₂ w hw], fun ⟨h1, h2⟩ ↦ ⟨hb₁ h1, hb₂ h2⟩⟩
    · rw [hs₂, hs₁]; cases seen <;> by_cases h1 : 1 ≤ χ₁.varOccL target <;>
        by_cases h2 : 1 ≤ χ₂.varOccL target <;>
        by_cases h12 : 1 ≤ χ₁.varOccL target + χ₂.varOccL target <;> simp [h1, h2, h12] <;> omega
    · rw [ht₁, ht₂, hs₁]; cases seen <;> by_cases h1 : 1 ≤ χ₁.varOccL target <;> simp [h1] <;> omega
    · rw [ha₁, ha₂, hs₁]; cases seen <;> by_cases h1 : 1 ≤ χ₁.varOccL target <;> simp [h1] <;> omega
  | existsDiag χ ih =>
    simp only [splitFormula, varOccL, IsBoundLinear]
    let ρ₂ := liftRen (liftRen ρ)
    obtain ⟨hs, ht, ha, hw, hb⟩ := ih ρ₂ target.succ.succ alt.succ.succ
      (liftRen_injective (liftRen_injective hρ)) (liftRen_ne_succ (liftRen_ne_succ halt)) seen
    have hρt : ρ₂ target.succ.succ = (ρ target).succ.succ := rfl
    rw [hρt] at ht
    refine ⟨hs, ht, ha, fun w hne ↦ hw w.succ.succ (fun h ↦
      hne (Fin.succ_inj.mp (Fin.succ_inj.mp h))), fun ⟨h0, h1, hbl⟩ ↦ ?_⟩
    exact ⟨(hw 0 fun h ↦ Fin.succ_ne_zero _ h.symm).le.trans h0,
      (hw 1 fun h ↦ Fin.succ_ne_zero _ (Fin.succ_inj.mp h.symm)).le.trans h1, hb hbl⟩

private def fromPartitioned {mL mR : ℕ} :
    (ψ : PartitionedFOL D mL mR) → ψ.IsLeftSubdyadicBound → LinearLeftFOL D mL mR
  | @PartitionedFOL.atomL _ _ _ k P args, hsub =>
    if hk0 : k = 0 then atom0 (P (hk0 ▸ Fin.elim0))
    else if hk1 : k = 1 then atom1 (fun a ↦ P (hk1 ▸ ![a])) (args ⟨0, by omega⟩)
    else
      have hk2 : k = 2 := by have := hsub.1; omega
      atom2 (fun a b ↦ P (hk2 ▸ ![a, b])) (args ⟨0, by omega⟩) (args ⟨1, by omega⟩)
        (fun h ↦ by have hinj := hsub.2 h; simp only [Fin.mk.injEq] at hinj; omega)
  | PartitionedFOL.atomR P args, _ => atomR P args
  | PartitionedFOL.not φ, hsub => not (fromPartitioned φ hsub)
  | PartitionedFOL.and φ₁ φ₂, hsub => and (fromPartitioned φ₁ hsub.1) (fromPartitioned φ₂ hsub.2)
  | PartitionedFOL.existsR φ, hsub => existsR (fromPartitioned φ hsub)
  | PartitionedFOL.existsL φ, hsub =>
    existsDiag (splitFormula (liftRen Fin.succ) 0 (0 : Fin (mL + 1)).succ
      (liftRen_injective (Fin.succ_injective mL))
      (liftRen_ne_succ fun w : Fin mL ↦ Fin.succ_ne_zero w) false (fromPartitioned φ hsub.2)).2

private theorem fromPartitioned_spec {mL mR : ℕ} (ψ : PartitionedFOL D mL mR)
    (hsub : ψ.IsLeftSubdyadicBound) :
    (∀ (xL : Fin mL → D) (xR : Fin mR → D),
      (fromPartitioned ψ hsub).eval xL xR ↔ ψ.eval xL xR) ∧
    (∀ w : Fin mL, (fromPartitioned ψ hsub).varOccL w = ψ.varOccL w) ∧
    (fromPartitioned ψ hsub).IsBoundLinear := by
  induction ψ with
  | @atomL _ _ k P args =>
    have hle : k ≤ 2 := hsub.1
    rcases k with _ | _ | _ | k
    · dsimp only [fromPartitioned]
      simp only [↓reduceDIte, PartitionedFOL.eval_atomL, PartitionedFOL.varOccL_atomL]
      exact ⟨fun _ _ ↦ eq_iff_iff.mp (congrArg P (funext fun i ↦ Fin.elim0 i)),
        fun _ ↦ by simp [varOccL], trivial⟩
    · dsimp only [fromPartitioned]; have hk0 : (1 : ℕ) ≠ 0 := by decide
      simp only [hk0, ↓reduceDIte, PartitionedFOL.eval_atomL, PartitionedFOL.varOccL_atomL]
      refine ⟨fun _ _ ↦ eq_iff_iff.mp (congrArg P (funext fun i ↦ by fin_cases i; rfl)),
        fun _ ↦ ?_, trivial⟩
      rw [Finset.card_filter, Fin.sum_univ_one]; rfl
    · dsimp only [fromPartitioned]
      have hk0 : (2 : ℕ) ≠ 0 := Nat.succ_ne_zero 1; have hk1 : (2 : ℕ) ≠ 1 := by decide
      simp only [hk0, hk1, ↓reduceDIte, PartitionedFOL.eval_atomL, PartitionedFOL.varOccL_atomL]
      refine ⟨fun _ _ ↦ eq_iff_iff.mp (congrArg P (funext fun i ↦ by fin_cases i <;> rfl)),
        fun _ ↦ ?_, trivial⟩
      rw [Finset.card_filter, Fin.sum_univ_two]; rfl
    · omega
  | atomR _ _ => exact ⟨fun _ _ ↦ Iff.rfl, fun _ ↦ rfl, trivial⟩
  | not _ ih =>
    obtain ⟨heval, hocc, hbl⟩ := ih hsub; exact ⟨fun xL xR ↦ not_congr (heval xL xR), hocc, hbl⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨he₁, ho₁, hb₁⟩ := ih₁ hsub.1; obtain ⟨he₂, ho₂, hb₂⟩ := ih₂ hsub.2
    exact ⟨fun xL xR ↦ and_congr (he₁ xL xR) (he₂ xL xR),
      fun w ↦ by dsimp only [fromPartitioned, varOccL]; rw [ho₁ w, ho₂ w]; rfl, ⟨hb₁, hb₂⟩⟩
  | existsR _ ih =>
    obtain ⟨heval, hocc, hbl⟩ := ih hsub
    exact ⟨fun xL xR ↦ exists_congr fun t ↦ heval xL (Fin.cons t xR), hocc, hbl⟩
  | @existsL mL mR φ ih =>
    obtain ⟨heval, hocc, hbl⟩ := ih hsub.2
    let χ := fromPartitioned φ hsub.2; let hρ := liftRen_injective (Fin.succ_injective mL)
    let halt := liftRen_ne_succ (fun w : Fin mL ↦ Fin.succ_ne_zero w)
    obtain ⟨_, ht, ha, hw, hb⟩ :=
      splitFormula_occ (liftRen Fin.succ) 0 (0 : Fin (mL + 1)).succ hρ halt false χ
    have h0_le2 : χ.varOccL 0 ≤ 2 := (hocc 0).le.trans hsub.1
    refine ⟨fun xL xR ↦ ?_, fun w ↦ ?_, ?_⟩
    · dsimp only [fromPartitioned, eval]; rw [PartitionedFOL.eval_existsL]
      refine exists_congr fun s ↦ (splitFormula_eval (liftRen Fin.succ) 0 (0 : Fin (mL + 1)).succ
        hρ halt false χ (Fin.cons s xL) (diagEnv s xL) xR (fun u ↦ ?_) rfl).trans
        (heval (Fin.cons s xL) xR)
      rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩ <;> rfl
    · dsimp only [fromPartitioned, varOccL]
      have hsucc : w.succ.succ = liftRen Fin.succ w.succ := rfl
      rw [hsucc, hw w.succ (Fin.succ_ne_zero w), hocc w.succ, PartitionedFOL.varOccL_existsL]
    · dsimp only [fromPartitioned, IsBoundLinear]
      have hρ0 : liftRen (Fin.succ : Fin mL → Fin (mL + 1)) 0 = 0 := rfl
      have hal1 : ((0 : Fin (mL + 1)).succ : Fin (mL + 2)) = 1 := rfl
      rw [hρ0] at ht; simp only [Bool.false_eq_true, ↓reduceIte] at ht ha
      exact ⟨ht.le.trans (Nat.min_le_left 1 _), by rw [← hal1, ha]; omega, hb hbl⟩

/-! ### Monad chains, left-splitting dyads, and matching-block normal forms -/

private def predLe {D : Type u} (A B : D → Prop) : Prop := ∀ x : D, A x → B x
private def relCompMonad {D : Type u} (K : D → D → Prop) (B : D → Prop) : D → Prop :=
  fun x ↦ ∃ y : D, K x y ∧ B y
private def IsMonadChain {D : Type u} (C : Set (D → Prop)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ C, predLe A B ∨ predLe B A
private def SplitsLeft {D : Type u} (K : D → D → Prop) (M : D → Prop) : Prop :=
  ∀ B : D → Prop, predLe (relCompMonad K B) M ∨ predLe M (relCompMonad K B)
private noncomputable def pickMin {D : Type u} (A B : D → Prop) : D → Prop :=
  @ite _ (predLe A B) (Classical.propDecidable _) A B
private theorem pickMin_mem {D : Type u} {C : Set (D → Prop)} {A B : D → Prop}
    (hA : A ∈ C) (hB : B ∈ C) : pickMin A B ∈ C := by
  classical dsimp only [pickMin]; split_ifs; exacts [hA, hB]
private theorem pickMin_iff {D : Type u} {A B : D → Prop}
    (hcmp : predLe A B ∨ predLe B A) (x : D) : pickMin A B x ↔ A x ∧ B x := by
  classical dsimp only [pickMin]; split_ifs with hAB
  · exact ⟨fun h ↦ ⟨h, hAB x h⟩, fun h ↦ h.1⟩
  · exact ⟨fun h ↦ ⟨hcmp.resolve_left hAB x h, h⟩, fun h ↦ h.2⟩
private theorem splitsLeft_top {D : Type u} (K : D → D → Prop) : SplitsLeft K (fun _ ↦ True) :=
  fun _ ↦ Or.inl fun _ _ ↦ trivial
private theorem splitsLeft_bot {D : Type u} (K : D → D → Prop) : SplitsLeft K (fun _ ↦ False) :=
  fun _ ↦ Or.inr fun _ h ↦ False.elim h
private theorem splitsLeft_congr {D : Type u} {K₁ K₂ : D → D → Prop} {M : D → Prop}
    (hK : ∀ x y, K₁ x y ↔ K₂ x y) (h : SplitsLeft K₁ M) : SplitsLeft K₂ M := fun B ↦ by
  have heq : relCompMonad K₁ B = relCompMonad K₂ B := by
    ext x; exact exists_congr fun y ↦ and_congr_left fun _ ↦ hK x y
  exact heq ▸ h B
private theorem splitsLeft_compl {D : Type u} {K : D → D → Prop} {A : D → Prop}
    (hsplit : SplitsLeft K A) : SplitsLeft (fun x y ↦ ¬ K x y) (fun x ↦ ¬ A x) := by
  classical intro B; by_contra hnot; dsimp only [predLe, relCompMonad] at hnot; push Not at hnot
  obtain ⟨⟨x₁, ⟨y₁, hnK₁, hBy₁⟩, hAx₁⟩, ⟨x₂, hnAx₂, hKx₂⟩⟩ := hnot
  rcases hsplit (fun y ↦ ¬ K x₁ y) with hle | hge
  · exact hnAx₂ (hle x₂ ⟨y₁, by_contra fun hnK ↦ hKx₂ y₁ hnK hBy₁, hnK₁⟩)
  · obtain ⟨y, hKy, hnKy⟩ := hge x₁ hAx₁; exact hnKy hKy
private theorem chain_fin_conj_mem {D : Type u} {C : Set (D → Prop)}
    (hchain : IsMonadChain C) (htop : (fun _ : D ↦ True) ∈ C) :
    ∀ {k : ℕ} (F : Fin k → D → Prop), (∀ i : Fin k, F i ∈ C) →
      ∃ M ∈ C, ∀ x : D, M x ↔ ∀ i : Fin k, F i x
  | 0, _, _ => ⟨fun _ ↦ True, htop, fun _ ↦ ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ trivial⟩⟩
  | k + 1, F, hF => by
    obtain ⟨M', hM'mem, hM'iff⟩ :=
      chain_fin_conj_mem hchain htop (fun j : Fin k ↦ F j.succ) (fun j ↦ hF j.succ)
    refine ⟨pickMin (F 0) M', pickMin_mem (hF 0) hM'mem, fun x ↦ ?_⟩
    rw [pickMin_iff (hchain (F 0) (hF 0) M' hM'mem) x, hM'iff x]
    exact ⟨fun ⟨h0, hs⟩ ↦ Fin.cases h0 hs, fun hall ↦ ⟨hall 0, fun j ↦ hall j.succ⟩⟩
private theorem cross_chain_comp {D : Type u} {K : D → D → Prop} {N₁ N₂ B₁ B₂ : D → Prop}
    (hsplit : SplitsLeft (fun s x ↦ K x s) N₁) (hB : predLe B₂ B₁) :
    predLe (relCompMonad K (fun s ↦ N₁ s ∧ B₁ s)) (relCompMonad K (fun s ↦ N₂ s ∧ B₂ s)) ∨
      predLe (relCompMonad K (fun s ↦ N₂ s ∧ B₂ s)) (relCompMonad K (fun s ↦ N₁ s ∧ B₁ s)) := by
  by_contra hnot; dsimp only [predLe, relCompMonad] at hnot; push Not at hnot
  obtain ⟨⟨_, ⟨s₁, _, hN₁s₁, hB₁s₁⟩, _⟩, ⟨x₂, ⟨s₂, hKx₂s₂, _, hB₂s₂⟩, hnP₁x₂⟩⟩ := hnot
  rcases hsplit (fun x ↦ x = x₂) with hle | hge
  · exact hnP₁x₂ s₂ hKx₂s₂ (hle s₂ ⟨x₂, hKx₂s₂, rfl⟩) (hB s₂ hB₂s₂)
  · obtain ⟨_, hKx₂s₁, rfl⟩ := hge s₁ hN₁s₁; exact hnP₁x₂ s₁ hKx₂s₁ hN₁s₁ hB₁s₁
private def extChain {D : Type u} (K : D → D → Prop) (Cx C₀ C₁ : Set (D → Prop)) : Set (D → Prop) :=
  Cx ∪ {P | ∃ N ∈ C₀, ∃ B ∈ C₁, P = relCompMonad K (fun s ↦ N s ∧ B s)}
private theorem isMonadChain_extChain {D : Type u} {K : D → D → Prop}
    {Cx C₀ C₁ : Set (D → Prop)} (hCx : IsMonadChain Cx) (hC₀ : IsMonadChain C₀)
    (hC₁ : IsMonadChain C₁) (hsplit_x : ∀ M ∈ Cx, SplitsLeft K M)
    (hsplit_0 : ∀ N ∈ C₀, SplitsLeft (fun s x ↦ K x s) N) :
    IsMonadChain (extChain K Cx C₀ C₁) := by
  rintro P₁ (hP₁ | ⟨N₁, hN₁, B₁, hB₁, rfl⟩) P₂ (hP₂ | ⟨N₂, hN₂, B₂, hB₂, rfl⟩)
  · exact hCx P₁ hP₁ P₂ hP₂
  · exact (hsplit_x P₁ hP₁ (fun s ↦ N₂ s ∧ B₂ s)).symm
  · exact hsplit_x P₂ hP₂ (fun s ↦ N₁ s ∧ B₁ s)
  · rcases hC₀ N₁ hN₁ N₂ hN₂ with hN12 | hN21 <;> rcases hC₁ B₁ hB₁ B₂ hB₂ with hB12 | hB21
    · exact Or.inl fun x ⟨s, hK, hN, hB⟩ ↦ ⟨s, hK, hN12 s hN, hB12 s hB⟩
    · exact cross_chain_comp (hsplit_0 N₁ hN₁) hB21
    · exact (cross_chain_comp (hsplit_0 N₂ hN₂) hB12).symm
    · exact Or.inr fun x ⟨s, hK, hN, hB⟩ ↦ ⟨s, hK, hN21 s hN, hB21 s hB⟩
private theorem splitsLeft_comp_extChain {D : Type u} {K₁ K₂ : D → D → Prop}
    {Cx C₀ C₁ : Set (D → Prop)} (hsplit_x : ∀ M ∈ Cx, SplitsLeft K₁ M)
    (hsplit_0 : ∀ N ∈ C₀, SplitsLeft (fun s x ↦ K₁ x s) N)
    (hsplit_1 : ∀ M₁ ∈ C₁, SplitsLeft K₂ M₁) :
    ∀ P ∈ extChain K₁ Cx C₀ C₁, SplitsLeft (fun x y ↦ ∃ s : D, K₁ x s ∧ K₂ s y) P := by
  rintro P (hP | ⟨N₀, hN₀, M₁, hM₁, rfl⟩) B
  · rcases hsplit_x P hP (relCompMonad K₂ B) with hle | hge
    · exact Or.inl fun x ⟨y, ⟨s, h1, h2⟩, hB⟩ ↦ hle x ⟨s, h1, y, h2, hB⟩
    · exact Or.inr fun x hPx ↦ let ⟨s, h1, y, h2, hB⟩ := hge x hPx; ⟨y, ⟨s, h1, h2⟩, hB⟩
  · by_contra hnot; dsimp only [predLe, relCompMonad] at hnot; push Not at hnot
    obtain ⟨⟨x₁, ⟨y₁, ⟨s₁, hK₁x₁s₁, hK₂s₁y₁⟩, hBy₁⟩, hnPx₁⟩,
      ⟨x₂, ⟨s₂, hK₁x₂s₂, hN₀s₂, hM₁s₂⟩, hnComp_x₂⟩⟩ := hnot
    rcases hsplit_0 N₀ hN₀ (fun x ↦ x = x₁) with hKleN | hNleK
    · have hnM₁s₁ : ¬ M₁ s₁ := fun hM₁s₁ ↦ hnPx₁ s₁ hK₁x₁s₁ (hKleN s₁ ⟨x₁, hK₁x₁s₁, rfl⟩) hM₁s₁
      rcases hsplit_1 M₁ hM₁ B with hKleM | hMleK
      · exact hnM₁s₁ (hKleM s₁ ⟨y₁, hK₂s₁y₁, hBy₁⟩)
      · obtain ⟨y₂, hK₂s₂y₂, hBy₂⟩ := hMleK s₂ hM₁s₂
        exact hnComp_x₂ y₂ ⟨s₂, hK₁x₂s₂, hK₂s₂y₂⟩ hBy₂
    · obtain ⟨_, hK₁x₁s₂, rfl⟩ := hNleK s₂ hN₀s₂; exact hnPx₁ s₂ hK₁x₁s₂ hN₀s₂ hM₁s₂
private theorem factor_edge_comp {D : Type u} {K₁ K₂ : D → D → Prop} {N₀ M₁ : D → Prop}
    (hsplit_0 : SplitsLeft (fun s x ↦ K₁ x s) N₀) (hsplit_1 : SplitsLeft K₂ M₁) (x y : D) :
    (∃ s : D, K₁ x s ∧ N₀ s ∧ M₁ s ∧ K₂ s y) ↔ (∃ s : D, K₁ x s ∧ K₂ s y) ∧
      relCompMonad K₁ (fun s ↦ N₀ s ∧ M₁ s) x ∧
      relCompMonad (fun y' s ↦ K₂ s y') (fun s ↦ M₁ s ∧ N₀ s) y := by
  refine ⟨fun ⟨s, h1, hN, hM, h2⟩ ↦ ⟨⟨s, h1, h2⟩, ⟨s, h1, hN, hM⟩, ⟨s, h2, hM, hN⟩⟩, ?_⟩
  rintro ⟨⟨s₀, h1₀, h2₀⟩, ⟨s₁, h1₁, hN₁, hM₁⟩, ⟨s₂, h2₂, hM₂, hN₂⟩⟩
  rcases hsplit_0 (fun x' ↦ x' = x) with hK₁le | hN₀le
  · rcases hsplit_1 (fun y' ↦ y' = y) with hK₂le | hM₁le
    · exact ⟨s₀, h1₀, hK₁le s₀ ⟨x, h1₀, rfl⟩, hK₂le s₀ ⟨y, h2₀, rfl⟩, h2₀⟩
    · obtain ⟨_, h2₁, rfl⟩ := hM₁le s₁ hM₁; exact ⟨s₁, h1₁, hN₁, hM₁, h2₁⟩
  · obtain ⟨_, h1₂, rfl⟩ := hN₀le s₂ hN₂; exact ⟨s₂, h1₂, hN₂, hM₂, h2₂⟩

private structure MatchingPDF {mL mR : ℕ} (χ : LinearLeftFOL D mL mR) where
  (mate : Fin mL → Fin mL) (C : Fin mL → Set (D → Prop)) (K : Fin mL → D → D → Prop) (k : ℕ)
  (M : Fin k → Fin mL → D → Prop) (useK : Fin k → Fin mL → Bool) (Q : Fin k → (Fin mR → D) → Prop)
  (mate_inv : ∀ u, mate (mate u) = u) (mate_zero : ∀ u, χ.varOccL u = 0 → mate u = u)
  (chain : ∀ u, IsMonadChain (C u)) (top_mem : ∀ u, (fun _ : D ↦ True) ∈ C u)
  (K_symm : ∀ u, mate u ≠ u → ∀ x y : D, K (mate u) y x ↔ K u x y)
  (splits : ∀ u, mate u ≠ u → ∀ A ∈ C u, SplitsLeft (K u) A)
  (M_mem : ∀ i u, M i u ∈ C u) (M_zero : ∀ i u, χ.varOccL u = 0 → M i u = fun _ ↦ True)
  (useK_symm : ∀ i u, useK i (mate u) = useK i u) (useK_diag : ∀ i u, mate u = u → useK i u = false)
  eval_iff : ∀ (xL : Fin mL → D) (xR : Fin mR → D), χ.eval xL xR ↔ ∃ i : Fin k,
    (∀ u : Fin mL, M i u (xL u)) ∧ (∀ u : Fin mL, useK i u = true → K u (xL u) (xL (mate u))) ∧
      Q i xR

private def dropTwoIndex {m : ℕ} (z : Fin (m + 2)) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : Fin m :=
  (z.pred hz0).pred fun h ↦ hz1 (by have hs := Fin.succ_pred z hz0; rw [h] at hs; exact hs.symm)
private theorem succ_succ_dropTwoIndex {m : ℕ} (z : Fin (m + 2)) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (dropTwoIndex z hz0 hz1).succ.succ = z := by
  dsimp only [dropTwoIndex]; rw [Fin.succ_pred, Fin.succ_pred]
private theorem succ_succ_ne_zero {m : ℕ} (w : Fin m) : w.succ.succ ≠ 0 := Fin.succ_ne_zero _
private theorem succ_succ_ne_one {m : ℕ} (w : Fin m) : w.succ.succ ≠ 1 :=
  fun h ↦ Fin.succ_ne_zero w (Fin.succ_inj.mp h)

/-! ### Diagonal quantifier elimination cases for `MatchingPDF` -/

private noncomputable def existsDiagClosedZeroOne {mL mR : ℕ}
    {χ : LinearLeftFOL D (mL + 2) mR} (P : MatchingPDF χ)
    (hm0 : P.mate 0 = 0 ∨ P.mate 0 = 1) (hm1 : P.mate 1 = 0 ∨ P.mate 1 = 1) :
    MatchingPDF (existsDiag χ) := by
  have hother : ∀ w : Fin mL, P.mate w.succ.succ ≠ 0 ∧ P.mate w.succ.succ ≠ 1 := fun w ↦
    ⟨fun h ↦ by
      have hw := congrArg P.mate h; rw [P.mate_inv] at hw
      rcases hm0 with h0 | h1 <;> [exact succ_succ_ne_zero w (hw.trans h0);
        exact succ_succ_ne_one w (hw.trans h1)],
     fun h ↦ by
      have hw := congrArg P.mate h; rw [P.mate_inv] at hw
      rcases hm1 with h0 | h1 <;> [exact succ_succ_ne_zero w (hw.trans h0);
        exact succ_succ_ne_one w (hw.trans h1)]⟩
  let mate' : Fin mL → Fin mL := fun w ↦ dropTwoIndex (P.mate w.succ.succ) (hother w).1 (hother w).2
  have hmate'_ss : ∀ w : Fin mL, (mate' w).succ.succ = P.mate w.succ.succ :=
    fun _ ↦ succ_succ_dropTwoIndex _ _ _
  have henv0 : ∀ (s : D) (xL : Fin mL → D), diagEnv s xL (P.mate 0) = s :=
    fun _ _ ↦ by rcases hm0 with h | h <;> simp [h]
  have henv1 : ∀ (s : D) (xL : Fin mL → D), diagEnv s xL (P.mate 1) = s :=
    fun _ _ ↦ by rcases hm1 with h | h <;> simp [h]
  refine { mate := mate', C := fun w ↦ P.C w.succ.succ, K := fun w ↦ P.K w.succ.succ, k := P.k
           M := fun i w ↦ P.M i w.succ.succ, useK := fun i w ↦ P.useK i w.succ.succ
           Q := fun i xR ↦ P.Q i xR ∧ ∃ s : D, P.M i 0 s ∧ P.M i 1 s ∧
             (P.useK i 0 = true → P.K 0 s s) ∧ (P.useK i 1 = true → P.K 1 s s)
           mate_inv := fun w ↦ Fin.succ_inj.mp (Fin.succ_inj.mp
             (by rw [hmate'_ss, hmate'_ss, P.mate_inv]))
           mate_zero := fun w h0 ↦ Fin.succ_inj.mp (Fin.succ_inj.mp
             (by rw [hmate'_ss, P.mate_zero w.succ.succ h0]))
           chain := fun w ↦ P.chain w.succ.succ, top_mem := fun w ↦ P.top_mem w.succ.succ
           K_symm := fun w hne x y ↦ by
             rw [hmate'_ss w]; exact P.K_symm w.succ.succ (fun h ↦ hne
               (Fin.succ_inj.mp (Fin.succ_inj.mp (by rw [hmate'_ss, h])))) x y
           splits := fun w hne A hA ↦ P.splits w.succ.succ (fun h ↦ hne
             (Fin.succ_inj.mp (Fin.succ_inj.mp (by rw [hmate'_ss, h])))) A hA
           M_mem := fun i w ↦ P.M_mem i w.succ.succ, M_zero := fun i _ h0 ↦ P.M_zero i _ h0
           useK_symm := fun i w ↦ by rw [hmate'_ss w, P.useK_symm i w.succ.succ]
           useK_diag := fun i w hd ↦ P.useK_diag i w.succ.succ (by rw [← hmate'_ss, hd])
           eval_iff := fun xL xR ↦ ?_ }
  dsimp only [eval]; simp only [P.eval_iff]
  refine ⟨fun ⟨s, i, hMa, hKa, hQi⟩ ↦ ⟨i, fun w ↦ hMa w.succ.succ, fun w hu ↦ ?_, hQi,
    s, hMa 0, hMa 1, fun hu0 ↦ by have hk := hKa 0 hu0; rwa [diagEnv_zero, henv0] at hk,
    fun hu1 ↦ by have hk := hKa 1 hu1; rwa [diagEnv_one, henv1] at hk⟩,
    fun ⟨i, hMa, hKa, hQi, s, hM0, hM1, hK0, hK1⟩ ↦ ⟨s, i, fun z ↦ ?_, fun z huz ↦ ?_, hQi⟩⟩
  · have hk := hKa w.succ.succ hu; rwa [← hmate'_ss w, diagEnv_succ_succ, diagEnv_succ_succ] at hk
  · rcases fin_succ_succ_cases z with rfl | rfl | ⟨w, rfl⟩; exacts [hM0, hM1, hMa w]
  · rcases fin_succ_succ_cases z with rfl | rfl | ⟨w, rfl⟩
    · rw [diagEnv_zero, henv0]; exact hK0 huz
    · rw [diagEnv_one, henv1]; exact hK1 huz
    · rw [← hmate'_ss w, diagEnv_succ_succ, diagEnv_succ_succ]; exact hKa w huz

private noncomputable def existsDiagSinglePaired {mL mR : ℕ}
    {χ : LinearLeftFOL D (mL + 2) mR} (P : MatchingPDF χ) (p q : Fin (mL + 2))
    (hpq : (p = 0 ∧ q = 1) ∨ (p = 1 ∧ q = 0)) (u₀ : Fin mL)
    (hmp : P.mate p = u₀.succ.succ) (hmq : P.mate q = q) : MatchingPDF (existsDiag χ) := by
  classical
  have hcover01 : ∀ z : Fin (mL + 2), z = p ∨ z = q ∨ ∃ w : Fin mL, z = w.succ.succ := fun z ↦ by
    rcases fin_succ_succ_cases z with rfl | rfl | ⟨w, rfl⟩
    · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
    · rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [Or.inr (Or.inl rfl), Or.inl rfl]
    · exact Or.inr (Or.inr ⟨w, rfl⟩)
  have hmu₀ : P.mate u₀.succ.succ = p := by rw [← hmp, P.mate_inv]
  have hss_ne_p : ∀ w : Fin mL, w.succ.succ ≠ p := fun w ↦ by
    rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [succ_succ_ne_zero w, succ_succ_ne_one w]
  have hss_ne_q : ∀ w : Fin mL, w.succ.succ ≠ q := fun w ↦ by
    rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [succ_succ_ne_one w, succ_succ_ne_zero w]
  have hmate_other : ∀ w : Fin mL, w ≠ u₀ → P.mate w.succ.succ ≠ 0 ∧ P.mate w.succ.succ ≠ 1 :=
    fun w hw ↦ by
      have hnep : P.mate w.succ.succ ≠ p := fun h ↦ hw (Fin.succ_inj.mp (Fin.succ_inj.mp
        (by have := congrArg P.mate h; rwa [P.mate_inv, hmp] at this)))
      have hneq : P.mate w.succ.succ ≠ q := fun h ↦
        hss_ne_q w (by have := congrArg P.mate h; rwa [P.mate_inv, hmq] at this)
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨hnep, hneq⟩, ⟨hneq, hnep⟩]
  let mate' : Fin mL → Fin mL := fun w ↦ if hw : w = u₀ then u₀
    else dropTwoIndex (P.mate w.succ.succ) (hmate_other w hw).1 (hmate_other w hw).2
  have hmate'_ss : ∀ w : Fin mL, w ≠ u₀ → (mate' w).succ.succ = P.mate w.succ.succ :=
    fun w hw ↦ by simp only [mate', hw, ↓reduceDIte]; exact succ_succ_dropTwoIndex _ _ _
  have hmate'_ne_u₀ : ∀ w : Fin mL, w ≠ u₀ → mate' w ≠ u₀ := fun w hw heq ↦ by
    have h1 := hmate'_ss w hw; rw [heq] at h1
    have h2 := congrArg P.mate h1; rw [hmu₀, P.mate_inv] at h2; exact hss_ne_p w h2.symm
  have hu₀_occ_ne : χ.varOccL u₀.succ.succ ≠ 0 := fun h0 ↦
    hss_ne_p u₀ (hmu₀ ▸ (P.mate_zero u₀.succ.succ h0).symm)
  let K₀ := P.K u₀.succ.succ
  have hmu₀_ne : P.mate u₀.succ.succ ≠ u₀.succ.succ := hmu₀ ▸ (hss_ne_p u₀).symm
  have hKp_symm : ∀ s x : D, P.K p s x ↔ K₀ x s := fun s x ↦ hmu₀ ▸ P.K_symm _ hmu₀_ne x s
  have hsplit_p : ∀ N ∈ P.C p, SplitsLeft (fun s x ↦ K₀ x s) N := fun N hN ↦
    splitsLeft_congr hKp_symm (P.splits p (hmp ▸ hss_ne_p u₀) N hN)
  let C' : Fin mL → Set (D → Prop) := fun w ↦
    if w = u₀ then extChain K₀ (P.C u₀.succ.succ) (P.C p) (P.C q) else P.C w.succ.succ
  let Pcomp : Fin P.k → D → Prop := fun i ↦ relCompMonad K₀ (fun s ↦ P.M i p s ∧ P.M i q s)
  let M' : Fin P.k → Fin mL → D → Prop := fun i w ↦
    if w = u₀ then
      if P.useK i u₀.succ.succ = true then pickMin (P.M i u₀.succ.succ) (Pcomp i)
      else P.M i u₀.succ.succ
    else P.M i w.succ.succ
  let useK' : Fin P.k → Fin mL → Bool := fun i w ↦ if w = u₀ then false else P.useK i w.succ.succ
  refine { mate := mate', C := C', K := fun w ↦ P.K w.succ.succ, k := P.k, M := M', useK := useK'
           Q := fun i xR ↦ P.Q i xR ∧
             (P.useK i u₀.succ.succ = false → ∃ s : D, P.M i p s ∧ P.M i q s)
           mate_inv := fun w ↦ by
             by_cases hw : w = u₀; · subst w; simp [mate']
             exact Fin.succ_inj.mp (Fin.succ_inj.mp
               (by rw [hmate'_ss (mate' w) (hmate'_ne_u₀ w hw), hmate'_ss w hw, P.mate_inv]))
           mate_zero := fun w h0 ↦ Fin.succ_inj.mp (Fin.succ_inj.mp
             (by rw [hmate'_ss w (fun h ↦ hu₀_occ_ne (h ▸ h0)), P.mate_zero _ h0]))
           chain := fun w ↦ by
             dsimp only [C']; split_ifs
             exacts [isMonadChain_extChain (P.chain u₀.succ.succ) (P.chain p) (P.chain q)
               (P.splits u₀.succ.succ hmu₀_ne) hsplit_p, P.chain w.succ.succ]
           top_mem := fun w ↦ by
             dsimp only [C']; split_ifs; exacts [Or.inl (P.top_mem u₀.succ.succ), P.top_mem _]
           K_symm := fun w hne x y ↦ by
             have hw : w ≠ u₀ := fun h ↦ by subst w; simp [mate'] at hne
             rw [hmate'_ss w hw]; exact P.K_symm w.succ.succ (fun h ↦ hne
               (Fin.succ_inj.mp (Fin.succ_inj.mp (by rw [hmate'_ss w hw, h])))) x y
           splits := fun w hne A hA ↦ by
             have hw : w ≠ u₀ := fun h ↦ by subst w; simp [mate'] at hne
             dsimp only [C'] at hA; simp only [hw, ↓reduceIte] at hA
             exact P.splits w.succ.succ (fun h ↦ hne
               (Fin.succ_inj.mp (Fin.succ_inj.mp (by rw [hmate'_ss w hw, h])))) A hA
           M_mem := fun i w ↦ by
             by_cases hw : w = u₀
             · subst w; dsimp only [M', C']; simp only [↓reduceIte]; split_ifs
               exacts [pickMin_mem (Or.inl (P.M_mem i u₀.succ.succ))
                 (Or.inr ⟨P.M i p, P.M_mem i p, P.M i q, P.M_mem i q, rfl⟩),
                 Or.inl (P.M_mem i u₀.succ.succ)]
             · dsimp only [M', C']; simp [hw, P.M_mem i w.succ.succ]
           M_zero := fun i w h0 ↦ by
             dsimp only [M']; simp [show w ≠ u₀ from fun h ↦ hu₀_occ_ne (h ▸ h0), P.M_zero i _ h0]
           useK_symm := fun i w ↦ by
             by_cases hw : w = u₀; · subst w; simp [mate', useK']
             dsimp only [useK']; simp only [hw, hmate'_ne_u₀ w hw, ↓reduceIte]
             rw [hmate'_ss w hw, P.useK_symm i w.succ.succ]
           useK_diag := fun i w hd ↦ by
             by_cases hw : w = u₀; · subst w; simp [useK']
             dsimp only [useK']; simp only [hw, ↓reduceIte]
             exact P.useK_diag i w.succ.succ (by rw [← hmate'_ss w hw, hd])
           eval_iff := fun xL xR ↦ ?_ }
  dsimp only [eval]; simp only [P.eval_iff]
  have henv_p (s : D) : diagEnv s xL p = s := by rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have henv_q (s : D) : diagEnv s xL q = s := by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  have huseK_p : ∀ i, P.useK i p = P.useK i u₀.succ.succ := fun i ↦ (hmp ▸ P.useK_symm i p).symm
  have huseK_q : ∀ i : Fin P.k, P.useK i q = false := fun i ↦ P.useK_diag i q hmq
  refine ⟨?_, ?_⟩
  · rintro ⟨s, i, hM_all, hK_all, hQi⟩
    refine ⟨i, fun w ↦ ?_, fun w huse ↦ ?_, hQi,
      fun _ ↦ ⟨s, by simpa [henv_p s] using hM_all p, by simpa [henv_q s] using hM_all q⟩⟩
    · by_cases hw : w = u₀
      · subst w; dsimp only [M']; simp only [↓reduceIte]
        cases huki : P.useK i u₀.succ.succ; · exact hM_all u₀.succ.succ
        simp only [↓reduceIte]
        rw [pickMin_iff ((P.splits u₀.succ.succ hmu₀_ne (P.M i u₀.succ.succ)
          (P.M_mem i u₀.succ.succ) _).symm) (xL u₀)]
        refine ⟨hM_all u₀.succ.succ, s, ?_,
          by simpa [henv_p s] using hM_all p, by simpa [henv_q s] using hM_all q⟩
        have hk := hK_all u₀.succ.succ huki; rwa [hmu₀, henv_p s, diagEnv_succ_succ] at hk
      · simpa [M', hw] using hM_all w.succ.succ
    · have hw : w ≠ u₀ := fun h ↦ by subst w; simp [useK'] at huse
      have hk := hK_all w.succ.succ (by simpa [useK', hw] using huse)
      rwa [← hmate'_ss w hw, diagEnv_succ_succ, diagEnv_succ_succ] at hk
  · rintro ⟨i, hM'_all, hK'_all, hQi, hQex⟩
    cases huki : P.useK i u₀.succ.succ with
    | false =>
      obtain ⟨s, hMp, hMq⟩ := hQex huki
      refine ⟨s, i, fun z ↦ ?_, fun z huz ↦ ?_, hQi⟩
      · rcases hcover01 z with rfl | rfl | ⟨w, rfl⟩
        · rwa [henv_p s]
        · rwa [henv_q s]
        · by_cases hw : w = u₀; · subst w; simpa [M', huki] using hM'_all u₀
          simpa [M', hw] using hM'_all w
      · rcases hcover01 z with rfl | rfl | ⟨w, rfl⟩
        · rw [huseK_p i, huki] at huz; cases huz
        · rw [huseK_q i] at huz; cases huz
        · by_cases hw : w = u₀; · subst w; rw [huki] at huz; cases huz
          rw [← hmate'_ss w hw, diagEnv_succ_succ, diagEnv_succ_succ]
          exact hK'_all w (by simp [useK', hw, huz])
    | true =>
      have hmu := hM'_all u₀; dsimp only [M'] at hmu; simp only [↓reduceIte, huki] at hmu
      rw [pickMin_iff ((P.splits u₀.succ.succ hmu₀_ne (P.M i u₀.succ.succ)
        (P.M_mem i u₀.succ.succ) _).symm) (xL u₀)] at hmu
      obtain ⟨hMu₀, s, hK₀s, hMp, hMq⟩ := hmu
      refine ⟨s, i, fun z ↦ ?_, fun z huz ↦ ?_, hQi⟩
      · rcases hcover01 z with rfl | rfl | ⟨w, rfl⟩
        · rwa [henv_p s]
        · rwa [henv_q s]
        · by_cases hw : w = u₀; · subst w; exact hMu₀
          simpa [M', hw] using hM'_all w
      · rcases hcover01 z with rfl | rfl | ⟨w, rfl⟩
        · rw [henv_p s, hmp, diagEnv_succ_succ]; exact (hKp_symm s (xL u₀)).mpr hK₀s
        · rw [huseK_q i] at huz; cases huz
        · by_cases hw : w = u₀; · subst w; rw [hmu₀, henv_p s, diagEnv_succ_succ]; exact hK₀s
          rw [← hmate'_ss w hw, diagEnv_succ_succ, diagEnv_succ_succ]
          exact hK'_all w (by simp [useK', hw, huz])

private noncomputable def existsDiagBothPaired {mL mR : ℕ}
    {χ : LinearLeftFOL D (mL + 2) mR} (P : MatchingPDF χ) (u₀ v₀ : Fin mL)
    (hmu₀ : P.mate 0 = u₀.succ.succ) (hmv₀ : P.mate 1 = v₀.succ.succ) :
    MatchingPDF (existsDiag χ) := by
  classical
  have huv_ne : u₀ ≠ v₀ := fun h ↦ by
    subst v₀; exact Fin.zero_ne_one (by rw [← P.mate_inv 0, hmu₀, ← hmv₀, P.mate_inv 1])
  have hmu₀_inv : P.mate u₀.succ.succ = 0 := by rw [← hmu₀, P.mate_inv]
  have hmv₀_inv : P.mate v₀.succ.succ = 1 := by rw [← hmv₀, P.mate_inv]
  have hu₀_occ_ne : χ.varOccL u₀.succ.succ ≠ 0 :=
    fun h0 ↦ succ_succ_ne_zero u₀ (hmu₀_inv ▸ (P.mate_zero u₀.succ.succ h0).symm)
  have hv₀_occ_ne : χ.varOccL v₀.succ.succ ≠ 0 :=
    fun h0 ↦ succ_succ_ne_one v₀ (hmv₀_inv ▸ (P.mate_zero v₀.succ.succ h0).symm)
  have hother : ∀ w : Fin mL, w ≠ u₀ → w ≠ v₀ → P.mate w.succ.succ ≠ 0 ∧ P.mate w.succ.succ ≠ 1 :=
    fun w hwu hwv ↦
      ⟨fun h ↦ hwu (Fin.succ_inj.mp (Fin.succ_inj.mp
        (by have := congrArg P.mate h; rwa [P.mate_inv, hmu₀] at this))),
       fun h ↦ hwv (Fin.succ_inj.mp (Fin.succ_inj.mp
        (by have := congrArg P.mate h; rwa [P.mate_inv, hmv₀] at this)))⟩
  let mate' : Fin mL → Fin mL := fun w ↦ if hwu : w = u₀ then v₀ else if hwv : w = v₀ then u₀
    else dropTwoIndex (P.mate w.succ.succ) (hother w hwu hwv).1 (hother w hwu hwv).2
  have hmate'_ss : ∀ w : Fin mL, w ≠ u₀ → w ≠ v₀ → (mate' w).succ.succ = P.mate w.succ.succ :=
    fun w hwu hwv ↦ by simp only [mate', hwu, hwv, ↓reduceDIte]; exact succ_succ_dropTwoIndex _ _ _
  have hmate'_other : ∀ w : Fin mL, w ≠ u₀ → w ≠ v₀ → mate' w ≠ u₀ ∧ mate' w ≠ v₀ :=
    fun w hwu hwv ↦
      ⟨fun heq ↦ succ_succ_ne_zero w (by
        have h1 := hmate'_ss w hwu hwv; rw [heq] at h1
        have h2 := congrArg P.mate h1; rw [hmu₀_inv, P.mate_inv] at h2; exact h2.symm),
       fun heq ↦ succ_succ_ne_one w (by
        have h1 := hmate'_ss w hwu hwv; rw [heq] at h1
        have h2 := congrArg P.mate h1; rw [hmv₀_inv, P.mate_inv] at h2; exact h2.symm)⟩
  let K₁ := P.K u₀.succ.succ; let K₂ := P.K 1
  let K₁₂ : D → D → Prop := fun x y ↦ ∃ s : D, K₁ x s ∧ K₂ s y
  have hmu₀_ne : P.mate u₀.succ.succ ≠ u₀.succ.succ := hmu₀_inv ▸ (succ_succ_ne_zero u₀).symm
  have hmv₀_ne : P.mate v₀.succ.succ ≠ v₀.succ.succ := hmv₀_inv ▸ (succ_succ_ne_one v₀).symm
  have hm1_ne : P.mate 1 ≠ 1 := hmv₀ ▸ succ_succ_ne_one v₀
  have hK0_symm : ∀ s x : D, P.K 0 s x ↔ K₁ x s := fun s x ↦ hmu₀_inv ▸ P.K_symm _ hmu₀_ne x s
  have hKv_symm : ∀ y s : D, P.K v₀.succ.succ y s ↔ K₂ s y := fun y s ↦ hmv₀ ▸ P.K_symm 1 hm1_ne s y
  have hsplit_0 : ∀ N ∈ P.C 0, SplitsLeft (fun s x ↦ K₁ x s) N :=
    fun N hN ↦ splitsLeft_congr hK0_symm (P.splits 0 (hmu₀ ▸ succ_succ_ne_zero u₀) N hN)
  have hsplit_1 : ∀ M₁ ∈ P.C 1, SplitsLeft K₂ M₁ := P.splits 1 hm1_ne
  have hsplit_v : ∀ Mv ∈ P.C v₀.succ.succ, SplitsLeft (fun y s ↦ K₂ s y) Mv :=
    fun Mv hMv ↦ splitsLeft_congr hKv_symm (P.splits v₀.succ.succ hmv₀_ne Mv hMv)
  let C' : Fin mL → Set (D → Prop) := fun w ↦
    if w = u₀ then extChain K₁ (P.C u₀.succ.succ) (P.C 0) (P.C 1)
    else if w = v₀ then extChain (fun y s ↦ K₂ s y) (P.C v₀.succ.succ) (P.C 1) (P.C 0)
    else P.C w.succ.succ
  let K' : Fin mL → D → D → Prop := fun w ↦
    if w = u₀ then K₁₂ else if w = v₀ then fun y x ↦ K₁₂ x y else P.K w.succ.succ
  let Pu : Fin P.k → D → Prop := fun i ↦ relCompMonad K₁ (fun s ↦ P.M i 0 s ∧ P.M i 1 s)
  let Pv : Fin P.k → D → Prop := fun i ↦
    relCompMonad (fun y s ↦ K₂ s y) (fun s ↦ P.M i 1 s ∧ P.M i 0 s)
  let M' : Fin P.k → Fin mL → D → Prop := fun i w ↦
    if w = u₀ then
      if P.useK i 0 = true then pickMin (P.M i u₀.succ.succ) (Pu i) else P.M i u₀.succ.succ
    else if w = v₀ then
      if P.useK i 1 = true then pickMin (P.M i v₀.succ.succ) (Pv i) else P.M i v₀.succ.succ
    else P.M i w.succ.succ
  let useK' : Fin P.k → Fin mL → Bool := fun i w ↦
    if w = u₀ ∨ w = v₀ then P.useK i 0 && P.useK i 1 else P.useK i w.succ.succ
  refine { mate := mate', C := C', K := K', k := P.k, M := M', useK := useK'
           Q := fun i xR ↦ P.Q i xR ∧
             (P.useK i 0 = false → P.useK i 1 = false → ∃ s : D, P.M i 0 s ∧ P.M i 1 s)
           mate_inv := fun w ↦ by
             by_cases hwu : w = u₀; · subst w; simp [mate', huv_ne.symm]
             by_cases hwv : w = v₀; · subst w; simp [mate']
             obtain ⟨hmu, hmv⟩ := hmate'_other w hwu hwv
             exact Fin.succ_inj.mp (Fin.succ_inj.mp
               (by rw [hmate'_ss (mate' w) hmu hmv, hmate'_ss w hwu hwv, P.mate_inv]))
           mate_zero := fun w h0 ↦ Fin.succ_inj.mp (Fin.succ_inj.mp (by
             rw [hmate'_ss w (fun h ↦ hu₀_occ_ne (h ▸ h0)) (fun h ↦ hv₀_occ_ne (h ▸ h0)),
               P.mate_zero w.succ.succ h0]))
           chain := fun w ↦ by
             dsimp only [C']; split_ifs
             exacts [isMonadChain_extChain (P.chain u₀.succ.succ) (P.chain 0) (P.chain 1)
               (P.splits u₀.succ.succ hmu₀_ne) hsplit_0,
               isMonadChain_extChain (P.chain _) (P.chain 1) (P.chain 0) hsplit_v hsplit_1,
               P.chain w.succ.succ]
           top_mem := fun w ↦ by
             dsimp only [C']; split_ifs
             exacts [Or.inl (P.top_mem u₀.succ.succ), Or.inl (P.top_mem v₀.succ.succ), P.top_mem _]
           K_symm := fun w hmne x y ↦ by
             by_cases hwu : w = u₀; · subst w; simp [mate', K', huv_ne.symm]
             by_cases hwv : w = v₀; · subst w; simp [mate', K', huv_ne.symm]
             obtain ⟨hmu, hmv⟩ := hmate'_other w hwu hwv
             simp only [K', hwu, hwv, hmu, hmv, ↓reduceIte]; rw [hmate'_ss w hwu hwv]
             exact P.K_symm w.succ.succ (fun h ↦ hmne
               (Fin.succ_inj.mp (Fin.succ_inj.mp (by rw [hmate'_ss w hwu hwv, h])))) x y
           splits := fun w hmne A hA ↦ by
             by_cases hwu : w = u₀
             · subst w; dsimp only [C', K'] at hA ⊢; simp only [↓reduceIte] at hA ⊢
               exact splitsLeft_comp_extChain (P.splits u₀.succ.succ hmu₀_ne) hsplit_0 hsplit_1 A hA
             · by_cases hwv : w = v₀
               · subst w; dsimp only [C', K'] at hA ⊢; simp only [huv_ne.symm, ↓reduceIte] at hA ⊢
                 exact splitsLeft_congr (fun _ _ ↦ exists_congr fun _ ↦ and_comm)
                   (splitsLeft_comp_extChain hsplit_v hsplit_1 hsplit_0 A hA)
               · dsimp only [C', K'] at hA ⊢; simp only [hwu, hwv, ↓reduceIte] at hA ⊢
                 exact P.splits w.succ.succ (fun h ↦ hmne
                   (Fin.succ_inj.mp (Fin.succ_inj.mp (by rw [hmate'_ss w hwu hwv, h])))) A hA
           M_mem := fun i w ↦ by
             by_cases hwu : w = u₀
             · subst w; dsimp only [M', C']; simp only [↓reduceIte]; split_ifs
               exacts [pickMin_mem (Or.inl (P.M_mem i u₀.succ.succ))
                 (Or.inr ⟨P.M i 0, P.M_mem i 0, P.M i 1, P.M_mem i 1, rfl⟩),
                 Or.inl (P.M_mem i u₀.succ.succ)]
             · by_cases hwv : w = v₀
               · subst w; dsimp only [M', C']; simp only [huv_ne.symm, ↓reduceIte]; split_ifs
                 exacts [pickMin_mem (Or.inl (P.M_mem i v₀.succ.succ))
                   (Or.inr ⟨P.M i 1, P.M_mem i 1, P.M i 0, P.M_mem i 0, rfl⟩),
                   Or.inl (P.M_mem i v₀.succ.succ)]
               · dsimp only [M', C']; simp [hwu, hwv, P.M_mem i w.succ.succ]
           M_zero := fun i w h0 ↦ by
             dsimp only [M']; simp [show w ≠ u₀ from fun h ↦ hu₀_occ_ne (h ▸ h0),
               show w ≠ v₀ from fun h ↦ hv₀_occ_ne (h ▸ h0), P.M_zero i w.succ.succ h0]
           useK_symm := fun i w ↦ by
             by_cases hwu : w = u₀; · subst w; simp [mate', useK']
             by_cases hwv : w = v₀; · subst w; simp [mate', useK']
             obtain ⟨hmu, hmv⟩ := hmate'_other w hwu hwv
             dsimp only [useK']; simp only [hwu, hwv, hmu, hmv, or_self, ↓reduceIte]
             rw [hmate'_ss w hwu hwv, P.useK_symm i w.succ.succ]
           useK_diag := fun i w hd ↦ by
             by_cases hwu : w = u₀; · subst w; simp [mate', huv_ne.symm] at hd
             by_cases hwv : w = v₀; · subst w; simp [mate', huv_ne, huv_ne.symm] at hd
             dsimp only [useK']; simp only [hwu, hwv, or_self, ↓reduceIte]
             exact P.useK_diag i w.succ.succ (by rw [← hmate'_ss w hwu hwv, hd])
           eval_iff := fun xL xR ↦ ?_ }
  dsimp only [eval]; simp only [P.eval_iff]
  have huseK_u₀ : ∀ i, P.useK i u₀.succ.succ = P.useK i 0 := fun i ↦ hmu₀ ▸ P.useK_symm i 0
  have huseK_v₀ : ∀ i, P.useK i v₀.succ.succ = P.useK i 1 := fun i ↦ hmv₀ ▸ P.useK_symm i 1
  refine ⟨?_, ?_⟩
  · rintro ⟨s, i, hMa, hKa, hQi⟩
    have hexK : P.useK i 0 = true → P.useK i 1 = true → K₁₂ (xL u₀) (xL v₀) := fun h0 h1 ↦ by
      have hk0 := hKa u₀.succ.succ (by rw [huseK_u₀, h0])
      rw [hmu₀_inv, diagEnv_succ_succ, diagEnv_zero] at hk0
      have hk1 := hKa 1 h1; rw [hmv₀, diagEnv_one, diagEnv_succ_succ] at hk1; exact ⟨s, hk0, hk1⟩
    refine ⟨i, fun w ↦ ?_, fun w hu ↦ ?_, hQi, fun _ _ ↦ ⟨s, hMa 0, hMa 1⟩⟩
    · by_cases hwu : w = u₀
      · subst w; dsimp only [M']; simp only [↓reduceIte]
        cases huk0 : P.useK i 0; · exact hMa u₀.succ.succ
        simp only [↓reduceIte]
        rw [pickMin_iff ((P.splits u₀.succ.succ hmu₀_ne (P.M i u₀.succ.succ)
          (P.M_mem i u₀.succ.succ) _).symm) (xL u₀)]
        refine ⟨hMa u₀.succ.succ, s, ?_, hMa 0, hMa 1⟩
        have hk := hKa u₀.succ.succ (by rw [huseK_u₀, huk0])
        rwa [hmu₀_inv, diagEnv_succ_succ, diagEnv_zero] at hk
      · by_cases hwv : w = v₀
        · subst w; dsimp only [M']; simp only [huv_ne.symm, ↓reduceIte]
          cases huk1 : P.useK i 1; · exact hMa v₀.succ.succ
          simp only [↓reduceIte]
          rw [pickMin_iff ((hsplit_v (P.M i v₀.succ.succ)
            (P.M_mem i v₀.succ.succ) _).symm) (xL v₀)]
          refine ⟨hMa v₀.succ.succ, s, ?_, hMa 1, hMa 0⟩
          have hk := hKa 1 huk1; rwa [hmv₀, diagEnv_one, diagEnv_succ_succ] at hk
        · simpa [M', hwu, hwv] using hMa w.succ.succ
    · by_cases hwu : w = u₀
      · subst w; dsimp only [useK'] at hu; simp only [true_or, ↓reduceIte, Bool.and_eq_true] at hu
        simpa [K', mate'] using hexK hu.1 hu.2
      · by_cases hwv : w = v₀
        · subst w; dsimp only [useK'] at hu; simp only [or_true, ↓reduceIte, Bool.and_eq_true] at hu
          simpa [K', mate', huv_ne.symm] using hexK hu.1 hu.2
        · have hk := hKa w.succ.succ (by simpa [useK', hwu, hwv] using hu)
          rw [← hmate'_ss w hwu hwv, diagEnv_succ_succ, diagEnv_succ_succ] at hk
          simpa [K', hwu, hwv] using hk
  · rintro ⟨i, hM'a, hK'a, hQi, hQex⟩
    have hMu_base : P.M i u₀.succ.succ (xL u₀) ∧ (P.useK i 0 = true → Pu i (xL u₀)) := by
      have hm := hM'a u₀; dsimp only [M'] at hm; simp only [↓reduceIte] at hm
      cases huk0 : P.useK i 0; · simpa [huk0] using hm
      simp only [huk0, ↓reduceIte] at hm
      rw [pickMin_iff ((P.splits u₀.succ.succ hmu₀_ne (P.M i u₀.succ.succ)
        (P.M_mem i u₀.succ.succ) _).symm) (xL u₀)] at hm; exact ⟨hm.1, fun _ ↦ hm.2⟩
    have hMv_base : P.M i v₀.succ.succ (xL v₀) ∧ (P.useK i 1 = true → Pv i (xL v₀)) := by
      have hm := hM'a v₀; dsimp only [M'] at hm; simp only [huv_ne.symm, ↓reduceIte] at hm
      cases huk1 : P.useK i 1; · simpa [huk1] using hm
      simp only [huk1, ↓reduceIte] at hm
      rw [pickMin_iff ((hsplit_v (P.M i v₀.succ.succ)
        (P.M_mem i v₀.succ.succ) _).symm) (xL v₀)] at hm; exact ⟨hm.1, fun _ ↦ hm.2⟩
    have hex_s : ∃ s : D, P.M i 0 s ∧ P.M i 1 s ∧
        (P.useK i 0 = true → K₁ (xL u₀) s) ∧ (P.useK i 1 = true → K₂ s (xL v₀)) := by
      cases huk0 : P.useK i 0 <;> cases huk1 : P.useK i 1
      · obtain ⟨s, h0, h1⟩ := hQex huk0 huk1
        exact ⟨s, h0, h1, fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩
      · obtain ⟨s, hK₂s, h1, h0⟩ := hMv_base.2 huk1
        exact ⟨s, h0, h1, fun h ↦ Bool.noConfusion h, fun _ ↦ hK₂s⟩
      · obtain ⟨s, hK₁s, h0, h1⟩ := hMu_base.2 huk0
        exact ⟨s, h0, h1, fun _ ↦ hK₁s, fun h ↦ Bool.noConfusion h⟩
      · obtain ⟨s, hK₁s, h0, h1, hK₂s⟩ := (factor_edge_comp (hsplit_0 (P.M i 0) (P.M_mem i 0))
          (hsplit_1 (P.M i 1) (P.M_mem i 1)) (xL u₀) (xL v₀)).mpr
          ⟨by simpa [K', mate'] using hK'a u₀ (by simp [useK', huk0, huk1]),
            hMu_base.2 huk0, hMv_base.2 huk1⟩
        exact ⟨s, h0, h1, fun _ ↦ hK₁s, fun _ ↦ hK₂s⟩
    obtain ⟨s, hM0, hM1, hK₁s, hK₂s⟩ := hex_s
    refine ⟨s, i, fun z ↦ ?_, fun z huz ↦ ?_, hQi⟩
    · rcases fin_succ_succ_cases z with rfl | rfl | ⟨w, rfl⟩
      · exact hM0
      · exact hM1
      · by_cases hwu : w = u₀; · subst w; exact hMu_base.1
        by_cases hwv : w = v₀; · subst w; exact hMv_base.1
        simpa [M', hwu, hwv] using hM'a w
    · rcases fin_succ_succ_cases z with rfl | rfl | ⟨w, rfl⟩
      · rw [hmu₀, diagEnv_zero, diagEnv_succ_succ]; exact (hK0_symm s (xL u₀)).mpr (hK₁s huz)
      · rw [hmv₀, diagEnv_one, diagEnv_succ_succ]; exact hK₂s huz
      · by_cases hwu : w = u₀
        · subst w; rw [hmu₀_inv, diagEnv_succ_succ, diagEnv_zero]; exact hK₁s (huseK_u₀ i ▸ huz)
        · by_cases hwv : w = v₀
          · subst w; rw [hmv₀_inv, diagEnv_succ_succ, diagEnv_one]
            exact (hKv_symm (xL v₀) s).mpr (hK₂s (huseK_v₀ i ▸ huz))
          · rw [← hmate'_ss w hwu hwv, diagEnv_succ_succ, diagEnv_succ_succ]
            simpa [K', hwu, hwv] using hK'a w (by simp [useK', hwu, hwv, huz])

/-! ### Main structural induction constructing `MatchingPDF` -/

private def matchingPDFOfRight {mL mR : ℕ} {χ : LinearLeftFOL D mL mR}
    (R : (Fin mR → D) → Prop) (hocc0 : ∀ u : Fin mL, χ.varOccL u = 0)
    (hev : ∀ xL xR, χ.eval xL xR ↔ R xR) : MatchingPDF χ where
  mate := id; C := fun _ ↦ {fun _ ↦ True}; K := fun _ _ _ ↦ True; k := 1
  M := fun _ _ _ ↦ True; useK := fun _ _ ↦ false; Q := fun _ ↦ R
  mate_inv := fun _ ↦ rfl; mate_zero := fun _ _ ↦ rfl
  chain := fun _ A hA B hB ↦ by
    rw [Set.mem_singleton_iff.mp hA, Set.mem_singleton_iff.mp hB]; exact Or.inl fun _ h ↦ h
  top_mem := fun _ ↦ rfl; K_symm := fun _ hne ↦ False.elim (hne rfl)
  splits := fun _ hne ↦ False.elim (hne rfl); M_mem := fun _ _ ↦ rfl; M_zero := fun _ _ _ ↦ rfl
  useK_symm := fun _ _ ↦ rfl; useK_diag := fun _ _ _ ↦ by have := hocc0; rfl
  eval_iff := fun xL xR ↦ (hev xL xR).trans
    ⟨fun hR ↦ ⟨0, fun _ ↦ trivial, fun _ h ↦ Bool.noConfusion h, hR⟩, fun ⟨_, _, _, hR⟩ ↦ hR⟩

private theorem hasMatchingPDF_of_linear {mL mR : ℕ} (χ : LinearLeftFOL D mL mR)
    (hbl : χ.IsBoundLinear) (hocc : ∀ u : Fin mL, χ.varOccL u ≤ 1) :
    Nonempty (MatchingPDF χ) := by
  classical
  induction χ with
  | atom0 b => exact ⟨matchingPDFOfRight (fun _ ↦ b) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl)⟩
  | atomR P args =>
    exact ⟨matchingPDFOfRight (fun xR ↦ P (fun i ↦ xR (args i))) (fun _ ↦ rfl) (fun _ _ ↦ Iff.rfl)⟩
  | atom1 P u₀ =>
    refine ⟨{
      mate := id, C := fun u ↦ if u = u₀ then {P, fun _ ↦ True} else {fun _ ↦ True}
      K := fun _ _ _ ↦ True, k := 1, M := fun _ u ↦ if u = u₀ then P else fun _ ↦ True
      useK := fun _ _ ↦ false, Q := fun _ _ ↦ True
      mate_inv := fun _ ↦ rfl, mate_zero := fun _ _ ↦ rfl
      chain := fun u A hA B hB ↦ by
        split_ifs at hA hB
        · rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
          exacts [Or.inl fun _ h ↦ h, Or.inl fun _ _ ↦ trivial,
            Or.inr fun _ _ ↦ trivial, Or.inl fun _ h ↦ h]
        · rw [Set.mem_singleton_iff.mp hA, Set.mem_singleton_iff.mp hB]; exact Or.inl fun _ h ↦ h
      top_mem := fun u ↦ by split_ifs; exacts [Or.inr rfl, rfl]
      K_symm := fun _ hne ↦ False.elim (hne rfl), splits := fun _ hne ↦ False.elim (hne rfl)
      M_mem := fun _ u ↦ by split_ifs; exacts [Or.inl rfl, rfl]
      M_zero := fun _ u h0 ↦ by
        dsimp only [varOccL] at h0 ⊢; simp [show u ≠ u₀ from fun h ↦ by subst u; simp at h0]
      useK_symm := fun _ _ ↦ rfl, useK_diag := fun _ _ _ ↦ rfl
      eval_iff := fun xL _ ↦ by
        dsimp only [eval]
        refine ⟨fun hP ↦ ⟨0, fun u ↦ ?_, fun _ h ↦ Bool.noConfusion h, trivial⟩,
          fun ⟨_, hall, _, _⟩ ↦ by simpa using hall u₀⟩
        split_ifs with hu; · subst u; exact hP
        · trivial }⟩
  | atom2 R u₀ v₀ hne =>
    let mate : Fin _ → Fin _ := fun u ↦ if u = u₀ then v₀ else if u = v₀ then u₀ else u
    refine ⟨{
      mate := mate, C := fun _ ↦ {fun _ ↦ True}
      K := fun u ↦ if u = u₀ then R else fun x y ↦ R y x, k := 1
      M := fun _ _ _ ↦ True, useK := fun _ u ↦ decide (u = u₀ ∨ u = v₀), Q := fun _ _ ↦ True
      mate_inv := fun u ↦ by
        by_cases hu : u = u₀; · subst u; simp [mate, hne.symm]
        by_cases hv : u = v₀; · subst u; simp [mate]
        simp [mate, hu, hv]
      mate_zero := fun u h0 ↦ by
        dsimp only [varOccL] at h0
        simp [mate, show u ≠ u₀ from fun h ↦ by subst u; simp at h0,
          show u ≠ v₀ from fun h ↦ by subst u; simp at h0]
      chain := fun _ A hA B hB ↦ by
        rw [Set.mem_singleton_iff.mp hA, Set.mem_singleton_iff.mp hB]; exact Or.inl fun _ h ↦ h
      top_mem := fun _ ↦ rfl
      K_symm := fun u hmne x y ↦ by
        by_cases hu : u = u₀; · subst u; simp [mate, hne.symm]
        by_cases hv : u = v₀; · subst u; simp [mate, hne.symm]
        exfalso; simp [mate, hu, hv] at hmne
      splits := fun _ _ A hA ↦ by rw [Set.mem_singleton_iff.mp hA]; exact splitsLeft_top _
      M_mem := fun _ _ ↦ rfl, M_zero := fun _ _ _ ↦ rfl
      useK_symm := fun _ u ↦ by
        by_cases hu : u = u₀; · subst u; simp [mate]
        by_cases hv : u = v₀; · subst u; simp [mate]
        simp [mate, hu, hv]
      useK_diag := fun _ u hd ↦ by
        by_cases hu : u = u₀; · subst u; simp [mate, hne.symm] at hd
        by_cases hv : u = v₀; · subst u; simp [mate, hne, hne.symm] at hd
        simp [hu, hv]
      eval_iff := fun xL _ ↦ by
        dsimp only [eval]
        refine ⟨fun hR ↦ ⟨0, fun _ ↦ trivial, fun u hu ↦ ?_, trivial⟩,
          fun ⟨_, _, hK, _⟩ ↦ by simpa [mate] using hK u₀ (by simp)⟩
        rcases decide_eq_true_eq.mp hu with rfl | rfl <;> simp [mate, hne.symm, hR] }⟩
  | existsR χ ih =>
    obtain ⟨P⟩ := ih hbl hocc
    refine ⟨{ P with
      Q := fun i xR ↦ ∃ t : D, P.Q i (Fin.cons t xR)
      eval_iff := fun xL xR ↦ by
        dsimp only [eval]; simp only [P.eval_iff]
        exact ⟨fun ⟨t, i, hM, hK, hQ⟩ ↦ ⟨i, hM, hK, t, hQ⟩,
          fun ⟨i, hM, hK, t, hQ⟩ ↦ ⟨t, i, hM, hK, hQ⟩⟩ }⟩
  | @and mL mR χ₁ χ₂ ih₁ ih₂ =>
    obtain ⟨P₁⟩ := ih₁ hbl.1 fun u ↦ by have := hocc u; dsimp only [varOccL] at this; omega
    obtain ⟨P₂⟩ := ih₂ hbl.2 fun u ↦ by have := hocc u; dsimp only [varOccL] at this; omega
    have hdisj : ∀ u : Fin mL, χ₁.varOccL u ≠ 0 → χ₂.varOccL u = 0 := fun u _ ↦ by
      have := hocc u; dsimp only [varOccL] at this; omega
    have hm₁_pres : ∀ u : Fin mL, χ₁.varOccL u ≠ 0 → χ₁.varOccL (P₁.mate u) ≠ 0 :=
      fun u hu h0 ↦ by
        by_cases hmu : P₁.mate u = u; · exact hu (hmu ▸ h0)
        have hm := P₁.mate_zero (P₁.mate u) h0; rw [P₁.mate_inv] at hm; exact hmu hm.symm
    have hm₂_pres : ∀ u : Fin mL, χ₁.varOccL u = 0 → χ₁.varOccL (P₂.mate u) = 0 := fun u hu ↦ by
      by_cases hmu : P₂.mate u = u; · rwa [hmu]
      by_contra h1ne; have hm := P₂.mate_zero (P₂.mate u) (hdisj (P₂.mate u) h1ne)
      rw [P₂.mate_inv] at hm; exact hmu hm.symm
    let mate : Fin mL → Fin mL := fun u ↦ if χ₁.varOccL u ≠ 0 then P₁.mate u else P₂.mate u
    let C : Fin mL → Set (D → Prop) := fun u ↦ if χ₁.varOccL u ≠ 0 then P₁.C u else P₂.C u
    let K : Fin mL → D → D → Prop := fun u ↦ if χ₁.varOccL u ≠ 0 then P₁.K u else P₂.K u
    let e : Fin (P₁.k * P₂.k) ≃ Fin P₁.k × Fin P₂.k := (Fintype.equivFinOfCardEq (by simp)).symm
    let M : Fin (P₁.k * P₂.k) → Fin mL → D → Prop := fun idx u ↦
      if χ₁.varOccL u ≠ 0 then P₁.M (e idx).1 u else P₂.M (e idx).2 u
    let useK : Fin (P₁.k * P₂.k) → Fin mL → Bool := fun idx u ↦
      if χ₁.varOccL u ≠ 0 then P₁.useK (e idx).1 u else P₂.useK (e idx).2 u
    refine ⟨{
      mate := mate, C := C, K := K, k := P₁.k * P₂.k, M := M, useK := useK
      Q := fun idx xR ↦ P₁.Q (e idx).1 xR ∧ P₂.Q (e idx).2 xR
      mate_inv := fun u ↦ by
        by_cases h1 : χ₁.varOccL u ≠ 0; · simp [mate, h1, hm₁_pres u h1, P₁.mate_inv u]
        push Not at h1; simp [mate, h1, hm₂_pres u h1, P₂.mate_inv u]
      mate_zero := fun u h0 ↦ by
        dsimp only [varOccL] at h0
        simp [mate, show χ₁.varOccL u = 0 by omega, P₂.mate_zero u (by omega)]
      chain := fun u ↦ by dsimp only [C]; split_ifs; exacts [P₁.chain u, P₂.chain u]
      top_mem := fun u ↦ by dsimp only [C]; split_ifs; exacts [P₁.top_mem u, P₂.top_mem u]
      K_symm := fun u hmne x y ↦ by
        by_cases h1 : χ₁.varOccL u ≠ 0
        · simp [mate, K, h1, hm₁_pres u h1, P₁.K_symm u (by simpa [mate, h1] using hmne) x y]
        · push Not at h1
          simp [mate, K, h1, hm₂_pres u h1, P₂.K_symm u (by simpa [mate, h1] using hmne) x y]
      splits := fun u hmne A hA ↦ by
        by_cases h1 : χ₁.varOccL u ≠ 0
        · dsimp only [C, K] at hA ⊢; simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte] at hA ⊢
          exact P₁.splits u (by simpa [mate, h1] using hmne) A hA
        · push Not at h1
          dsimp only [C, K] at hA ⊢; simp only [ne_eq, h1, not_true_eq_false, ↓reduceIte] at hA ⊢
          exact P₂.splits u (by simpa [mate, h1] using hmne) A hA
      M_mem := fun idx u ↦ by dsimp only [M, C]; split_ifs; exacts [P₁.M_mem _ u, P₂.M_mem _ u]
      M_zero := fun idx u h0 ↦ by
        dsimp only [varOccL] at h0
        simp [M, show χ₁.varOccL u = 0 by omega, P₂.M_zero _ u (by omega)]
      useK_symm := fun idx u ↦ by
        by_cases h1 : χ₁.varOccL u ≠ 0; · simp [mate, useK, h1, hm₁_pres u h1, P₁.useK_symm _ u]
        push Not at h1; simp [mate, useK, h1, hm₂_pres u h1, P₂.useK_symm _ u]
      useK_diag := fun idx u hdiag ↦ by
        by_cases h1 : χ₁.varOccL u ≠ 0
        · simp only [mate, ne_eq, h1, not_false_eq_true, ↓reduceIte] at hdiag
          simp [useK, h1, P₁.useK_diag _ u hdiag]
        · push Not at h1; simp only [mate, ne_eq, h1, not_true_eq_false, ↓reduceIte] at hdiag
          simp [useK, h1, P₂.useK_diag _ u hdiag]
      eval_iff := fun xL xR ↦ by
        dsimp only [eval]; rw [P₁.eval_iff, P₂.eval_iff]; refine ⟨?_, ?_⟩
        · rintro ⟨⟨i₁, hM₁a, hK₁a, hQ₁a⟩, ⟨i₂, hM₂a, hK₂a, hQ₂a⟩⟩
          refine ⟨e.symm (i₁, i₂), fun u ↦ ?_, fun u hu ↦ ?_,
            by rw [e.apply_symm_apply]; exact ⟨hQ₁a, hQ₂a⟩⟩
          · dsimp only [M]; rw [e.apply_symm_apply]; split_ifs; exacts [hM₁a u, hM₂a u]
          · dsimp only [useK] at hu; rw [e.apply_symm_apply] at hu
            by_cases h1 : χ₁.varOccL u ≠ 0
            · simpa [K, mate, h1] using hK₁a u (by simpa [h1] using hu)
            · push Not at h1; simpa [K, mate, h1] using hK₂a u (by simpa [h1] using hu)
        · rintro ⟨idx, hMa, hKa, hQ₁a, hQ₂a⟩
          refine ⟨⟨(e idx).1, fun u ↦ ?_, fun u hu ↦ ?_, hQ₁a⟩,
            ⟨(e idx).2, fun u ↦ ?_, fun u hu ↦ ?_, hQ₂a⟩⟩
          · by_cases h1 : χ₁.varOccL u ≠ 0; · simpa [M, h1] using hMa u
            push Not at h1; rw [P₁.M_zero _ u h1]; trivial
          · by_cases h1 : χ₁.varOccL u ≠ 0
            · simpa [K, mate, h1] using hKa u (by simp [useK, h1, hu])
            · push Not at h1; rw [P₁.useK_diag _ u (P₁.mate_zero u h1)] at hu; cases hu
          · by_cases h1 : χ₁.varOccL u ≠ 0; · rw [P₂.M_zero _ u (hdisj u h1)]; trivial
            push Not at h1; simpa [M, h1] using hMa u
          · by_cases h1 : χ₁.varOccL u ≠ 0
            · rw [P₂.useK_diag _ u (P₂.mate_zero u (hdisj u h1))] at hu; cases hu
            · push Not at h1; simpa [K, mate, h1] using hKa u (by simp [useK, h1, hu]) }⟩
  | @not mL mR χ ih =>
    obtain ⟨P⟩ := ih hbl hocc
    let C' : Fin mL → Set (D → Prop) := fun u ↦
      {A | A = (fun _ ↦ True) ∨ A = (fun _ ↦ False) ∨ ∃ B ∈ P.C u, A = fun a ↦ ¬ B a}
    have hch' : ∀ u : Fin mL, IsMonadChain (C' u) := fun u A₁ hA₁ A₂ hA₂ ↦ by
      rcases hA₁ with rfl | rfl | ⟨B₁, hB₁, rfl⟩
      · exact Or.inr fun _ _ ↦ trivial
      · exact Or.inl fun _ h ↦ False.elim h
      · rcases hA₂ with rfl | rfl | ⟨B₂, hB₂, rfl⟩
        · exact Or.inl fun _ _ ↦ trivial
        · exact Or.inr fun _ h ↦ False.elim h
        · rcases P.chain u B₁ hB₁ B₂ hB₂ with h12 | h21
          exacts [Or.inr fun x hn2 h1 ↦ hn2 (h12 x h1), Or.inl fun x hn1 h2 ↦ hn1 (h21 x h2)]
    have htop' : ∀ u : Fin mL, (fun _ : D ↦ True) ∈ C' u := fun _ ↦ Or.inl rfl
    let Choice := Unit ⊕ Fin mL ⊕ Fin mL
    let e : Fin (Fintype.card (Fin P.k → Choice)) ≃ (Fin P.k → Choice) :=
      (Fintype.equivFin (Fin P.k → Choice)).symm
    have hconj_ex : ∀ (ch : Fin P.k → Choice) (u : Fin mL),
        ∃ A ∈ C' u, ∀ x : D, A x ↔ ∀ i : Fin P.k, ch i = Sum.inr (Sum.inl u) → ¬ P.M i u x :=
      fun ch u ↦ by
        let F : Fin P.k → D → Prop := fun i ↦
          if ch i = Sum.inr (Sum.inl u) then fun a ↦ ¬ P.M i u a else fun _ ↦ True
        have hF : ∀ i : Fin P.k, F i ∈ C' u := fun i ↦ by
          dsimp only [F]; split_ifs
          exacts [Or.inr (Or.inr ⟨P.M i u, P.M_mem i u, rfl⟩), Or.inl rfl]
        obtain ⟨A, hAmem, hAiff⟩ := chain_fin_conj_mem (hch' u) (htop' u) F hF
        exact ⟨A, hAmem, fun x ↦ (hAiff x).trans
          ⟨fun hall i hci ↦ by simpa [F, hci] using hall i,
           fun hall i ↦ by dsimp only [F]; split_ifs with hci; exacts [hall i hci, trivial]⟩⟩
    let M' : Fin (Fintype.card (Fin P.k → Choice)) → Fin mL → D → Prop := fun idx u ↦
      if χ.varOccL u = 0 then fun _ ↦ True else Classical.choose (hconj_ex (e idx) u)
    let useK' : Fin (Fintype.card (Fin P.k → Choice)) → Fin mL → Bool := fun idx u ↦
      decide (P.mate u ≠ u ∧ ∃ i : Fin P.k,
        e idx i = Sum.inr (Sum.inr u) ∨ e idx i = Sum.inr (Sum.inr (P.mate u)))
    refine ⟨{
      mate := P.mate, C := C', K := fun u x y ↦ ¬ P.K u x y
      k := Fintype.card (Fin P.k → Choice), M := M', useK := useK'
      Q := fun idx xR ↦
        (∀ i : Fin P.k, e idx i = Sum.inl () → ¬ P.Q i xR) ∧
        (∀ (i : Fin P.k) (u : Fin mL), e idx i = Sum.inr (Sum.inl u) → χ.varOccL u ≠ 0) ∧
        (∀ (i : Fin P.k) (u : Fin mL), e idx i = Sum.inr (Sum.inr u) → P.useK i u = true)
      mate_inv := P.mate_inv, mate_zero := P.mate_zero, chain := hch', top_mem := htop'
      K_symm := fun u hmne x y ↦ not_congr (P.K_symm u hmne x y)
      splits := fun u hmne A hA ↦ by
        rcases hA with rfl | rfl | ⟨B, hB, rfl⟩
        exacts [splitsLeft_top _, splitsLeft_bot _, splitsLeft_compl (P.splits u hmne B hB)]
      M_mem := fun idx u ↦ by
        dsimp only [M']; split_ifs
        exacts [htop' u, (Classical.choose_spec (hconj_ex (e idx) u)).1]
      M_zero := fun _ u h0 ↦ by dsimp only [varOccL] at h0; simp [M', h0]
      useK_symm := fun idx u ↦ by
        dsimp only [useK']; rw [decide_eq_decide, P.mate_inv u]
        exact ⟨fun ⟨hne, i, h⟩ ↦ ⟨fun hm ↦ hne hm.symm, i, h.symm⟩,
          fun ⟨hne, i, h⟩ ↦ ⟨fun hm ↦ hne hm.symm, i, h.symm⟩⟩
      useK_diag := fun idx u hdiag ↦ by simp [useK', hdiag]
      eval_iff := fun xL xR ↦ by
        dsimp only [eval]; rw [P.eval_iff]; push Not; refine ⟨?_, ?_⟩
        · intro hall
          have hch_ex : ∀ i : Fin P.k, ∃ c : Choice,
              match c with
              | Sum.inl () => ¬ P.Q i xR
              | Sum.inr (Sum.inl u) => χ.varOccL u ≠ 0 ∧ ¬ P.M i u (xL u)
              | Sum.inr (Sum.inr u) =>
                P.useK i u = true ∧ ¬ P.K u (xL u) (xL (P.mate u)) := fun i ↦ by
            by_cases hQi : P.Q i xR
            · by_cases hMi : ∀ u : Fin mL, P.M i u (xL u)
              · have hexK : ∃ u : Fin mL,
                    P.useK i u = true ∧ ¬ P.K u (xL u) (xL (P.mate u)) := by
                  by_contra hno; push Not at hno; exact hall i hMi hno hQi
                obtain ⟨u, huki, hnKi⟩ := hexK; exact ⟨Sum.inr (Sum.inr u), huki, hnKi⟩
              · obtain ⟨u, hnMu⟩ := not_forall.mp hMi
                exact ⟨Sum.inr (Sum.inl u), fun h0 ↦ hnMu (by rw [P.M_zero i u h0]; trivial), hnMu⟩
            · exact ⟨Sum.inl (), hQi⟩
          choose ch hch_spec using hch_ex
          refine ⟨e.symm ch, fun u ↦ ?_, fun u hu ↦ ?_,
            fun i hci ↦ ?_, fun i u hci ↦ ?_, fun i u hci ↦ ?_⟩
          · dsimp only [M']; split_ifs; · trivial
            rw [e.apply_symm_apply]
            refine ((Classical.choose_spec (hconj_ex ch u)).2 (xL u)).mpr fun i hci ↦ ?_
            have hs := hch_spec i; rw [hci] at hs; exact hs.2
          · dsimp only [useK'] at hu; rw [e.apply_symm_apply, decide_eq_true_eq] at hu
            obtain ⟨hmne, i, hci | hci⟩ := hu
            · have hs := hch_spec i; rw [hci] at hs; exact hs.2
            · have hs := hch_spec i; rw [hci] at hs; dsimp only at hs; rw [P.mate_inv u] at hs
              exact fun hK ↦ hs.2 ((P.K_symm u hmne (xL u) (xL (P.mate u))).mpr hK)
          · rw [e.apply_symm_apply] at hci; have hs := hch_spec i; rwa [hci] at hs
          · rw [e.apply_symm_apply] at hci; have hs := hch_spec i; rw [hci] at hs; exact hs.1
          · rw [e.apply_symm_apply] at hci; have hs := hch_spec i; rw [hci] at hs; exact hs.1
        · rintro ⟨idx, hM'a, hK'a, hQ1, hQ2, hQ3⟩ i hMi hKi
          rcases hci : e idx i with ⟨⟩ | (u | u)
          · exact hQ1 i hci
          · have hm := hM'a u; dsimp only [M'] at hm; simp only [hQ2 i u hci, ↓reduceIte] at hm
            exact False.elim
              (((Classical.choose_spec (hconj_ex (e idx) u)).2 (xL u)).mp hm i hci (hMi u))
          · have huki := hQ3 i u hci
            have hmne : P.mate u ≠ u := fun hd ↦ by rw [P.useK_diag i u hd] at huki; cases huki
            exact False.elim
              (hK'a u (decide_eq_true_eq.mpr ⟨hmne, i, Or.inl hci⟩) (hKi u huki)) }⟩
  | @existsDiag mL mR χ ih =>
    obtain ⟨P⟩ := ih hbl.2.2 fun u ↦ by
      rcases fin_succ_succ_cases u with rfl | rfl | ⟨w, rfl⟩; exacts [hbl.1, hbl.2.1, hocc w]
    by_cases hm01 : P.mate 0 = 1
    · exact ⟨existsDiagClosedZeroOne P (Or.inr hm01) (Or.inl (by rw [← hm01, P.mate_inv]))⟩
    · have hm10_ne : P.mate 1 ≠ 0 := fun h ↦ hm01 (by rw [← h, P.mate_inv])
      by_cases hm00 : P.mate 0 = 0
      · by_cases hm11 : P.mate 1 = 1
        · exact ⟨existsDiagClosedZeroOne P (Or.inl hm00) (Or.inr hm11)⟩
        · exact ⟨existsDiagSinglePaired P 1 0 (Or.inr ⟨rfl, rfl⟩)
            (dropTwoIndex (P.mate 1) hm10_ne hm11)
            (succ_succ_dropTwoIndex (P.mate 1) hm10_ne hm11).symm hm00⟩
      · let u₀ := dropTwoIndex (P.mate 0) hm00 hm01
        have hmu₀ : P.mate 0 = u₀.succ.succ := (succ_succ_dropTwoIndex (P.mate 0) hm00 hm01).symm
        by_cases hm11 : P.mate 1 = 1
        · exact ⟨existsDiagSinglePaired P 0 1 (Or.inl ⟨rfl, rfl⟩) u₀ hmu₀ hm11⟩
        · exact ⟨existsDiagBothPaired P u₀ (dropTwoIndex (P.mate 1) hm10_ne hm11) hmu₀
            (succ_succ_dropTwoIndex (P.mate 1) hm10_ne hm11).symm⟩

end LinearLeftFOL

namespace PartitionedFOL

/-- **Nested-Monad Partitioned Disjunctive Form Theorem**: if `ψ : PartitionedFOL D 1 mR` has at
most one occurrence of its left free variable (`ψ.varOccL 0 ≤ 1`) and satisfies the left subdyadic
explication bound (`ψ.IsLeftSubdyadicBound`), then `ψ` admits a Partitioned Disjunctive Form
`ψ.eval ![x₀] xR ↔ ∃ i : Fin k, P i x₀ ∧ Q i xR` whose left monads `P : Fin k → D → Prop` form an
implication chain (`(∀ a, P i a → P j a) ∨ (∀ a, P j a → P i a)`). -/
theorem exists_nested_monad_pdf {D : Type u} {mR : ℕ}
    (ψ : PartitionedFOL D 1 mR) (hocc : ψ.varOccL 0 ≤ 1)
    (hsub : ψ.IsLeftSubdyadicBound) :
    ∃ (k : ℕ) (P : Fin k → D → Prop) (Q : Fin k → (Fin mR → D) → Prop),
      (∀ i j : Fin k, (∀ a : D, P i a → P j a) ∨ (∀ a : D, P j a → P i a)) ∧
      ∀ (x₀ : D) (xR : Fin mR → D), ψ.eval ![x₀] xR ↔ ∃ i : Fin k, P i x₀ ∧ Q i xR := by
  obtain ⟨heval_lin, hocc_lin, hbl⟩ := LinearLeftFOL.fromPartitioned_spec ψ hsub
  have hocc_all : ∀ u : Fin 1, (LinearLeftFOL.fromPartitioned ψ hsub).varOccL u ≤ 1 := fun u ↦ by
    rw [Subsingleton.elim u 0]; exact (hocc_lin 0).le.trans hocc
  obtain ⟨P⟩ := LinearLeftFOL.hasMatchingPDF_of_linear
    (LinearLeftFOL.fromPartitioned ψ hsub) hbl hocc_all
  refine ⟨P.k, fun i ↦ P.M i 0, P.Q,
    fun i j ↦ P.chain 0 (P.M i 0) (P.M_mem i 0) (P.M j 0) (P.M_mem j 0), fun x₀ xR ↦ ?_⟩
  rw [← heval_lin ![x₀] xR, P.eval_iff ![x₀] xR]
  refine exists_congr fun i ↦ ⟨fun ⟨hM, _, hQ⟩ ↦ ⟨hM 0, hQ⟩, fun ⟨hM0, hQ⟩ ↦
    ⟨fun u ↦ by rw [Subsingleton.elim u 0]; exact hM0, fun u hu ↦ ?_, hQ⟩⟩
  rw [Subsingleton.elim u 0, P.useK_diag i 0 (Subsingleton.elim (P.mate 0) 0)] at hu; cases hu

end PartitionedFOL

/-! ### Unconditional general irreducibility of teridentity and pluridentities -/

/-- **General irreducibility of teridentity on arbitrary nontrivial domains**: on every domain `D`
with at least two distinct elements (including finite domains where `I_3` is disconnected),
teridentity `I_3` is not generally reducible to monads and dyads. -/
theorem not_isGenerallyReducibleTo_two_teridentity (D : Type u) [Nontrivial D] :
    ¬ IsGenerallyReducibleTo (pluridentity D 3) 2 := by
  classical
  rintro ⟨φ, hexp, hmax, heval⟩
  obtain ⟨p₀, p₁, p₂, ψ, hp01, hp02, _, hocc, hsub, hψ⟩ :=
    φ.exists_isolated_port_partitioned hexp hmax
  obtain ⟨k, P, Q, hchain, hpdf⟩ := ψ.exists_nested_monad_pdf hocc hsub
  obtain ⟨a, b, hab⟩ := exists_pair_ne D
  have h_eval : ∀ x : Fin 3 → D, pluridentity D 3 x ↔
      ∃ i : Fin k, P i (x p₀) ∧ Q i ![x p₁, x p₂] := fun x ↦ by
    rw [← heval]; exact (hψ x).trans (hpdf (x p₀) ![x p₁, x p₂])
  have hmix : ∀ {u v : D} {j : Fin k}, P j u → Q j ![v, v] → u = v := fun {u v j} hPu hQv ↦ by
    let x : Fin 3 → D := fun q ↦ if q = p₀ then u else v
    have hx0 : x p₀ = u := by simp [x]
    have hx12 : ![x p₁, x p₂] = ![v, v] := by
      ext r; fin_cases r <;> simp [x, hp01.symm, hp02.symm]
    have hx : pluridentity D 3 x := (h_eval x).mpr ⟨j, hx0.symm ▸ hPu, hx12.symm ▸ hQv⟩
    have hx1 : x p₁ = v := ite_eq_right_iff.mpr fun h ↦ False.elim (hp01 h.symm)
    have heq := hx p₀ p₁; rwa [hx0, hx1] at heq
  obtain ⟨ia, hPa, hQa⟩ := (h_eval (fun _ ↦ a)).mp (fun _ _ ↦ rfl)
  obtain ⟨ib, hPb, hQb⟩ := (h_eval (fun _ ↦ b)).mp (fun _ _ ↦ rfl)
  rcases hchain ia ib with hab_c | hba_c
  · exact hab (hmix (hab_c a hPa) hQb)
  · exact hab (hmix (hba_c b hPb) hQa).symm

private theorem isGenerallyReducibleTo_two_pluridentity_pred {D : Type u} (m : ℕ)
    (hred : IsGenerallyReducibleTo (pluridentity D (m + 2)) 2) :
    IsGenerallyReducibleTo (pluridentity D (m + 1)) 2 := by
  obtain ⟨φ, ⟨hb, hfree⟩, hmax, heval⟩ := hred
  refine ⟨ExplicatedFOL.exists_ φ, ⟨?_, fun v ↦ ?_⟩, ?_, ?_⟩
  · rw [ExplicatedFOL.isBoundExplicated_exists]; exact ⟨(hfree 0).trans (by decide : 1 ≤ 2), hb⟩
  · rw [ExplicatedFOL.varOcc_exists]; exact hfree v.succ
  · rw [ExplicatedFOL.maxArity_exists]; exact hmax
  · ext x; rw [ExplicatedFOL.eval_exists, heval]; exact exists_pluridentity_succ m x

/-- **General irreducibility of higher pluridentities on arbitrary nontrivial domains**: on every
domain `D` with at least two distinct elements, no pluridentity `I_n` (`3 ≤ n`) is generally
reducible to monads and dyads. -/
theorem not_isGenerallyReducibleTo_two_pluridentity (D : Type u) [Nontrivial D]
    {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsGenerallyReducibleTo (pluridentity D n) 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  induction k with
  | zero => exact not_isGenerallyReducibleTo_two_teridentity D
  | succ k ih =>
    exact fun hred ↦ ih (by omega) (isGenerallyReducibleTo_two_pluridentity_pred (k + 2) hred)

end Papers.arxiv_2406_14058
