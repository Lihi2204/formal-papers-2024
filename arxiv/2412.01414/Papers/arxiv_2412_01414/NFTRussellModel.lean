module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrzej Indrzejczak, "Towards
   Proof-Theoretic Formulation of the General Theory of Term-Forming Operators",
   arXiv:2412.01414, https://arxiv.org/abs/2412.01414, DOI:
   https://doi.org/10.1007/978-3-031-43513-3_8. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01414.NFTBoundStratification

/-!
# Russell-Parameter Non-Congruence Model (`s3Eval`)

Constructs the semantic model (`Val`, `SemTerm`, `SemFormula`, `s3EvalTerm`, `s3EvalFormula`)
used to separate unrestricted `(2LL)` in `GPCI + nfTennantAxioms` from `ValidNFTwoLL`, `GTNF`,
and `GTNF'` (`Theorem 5`, `main.tex`, line 1107, `arXiv:2412.01414`).
Parameters `0` and `1` are identified (`parClass`), stratified abstracts receive extensional set
values, and unstratified abstracts receive distinct syntactic terms (`Val.unstrat`) sharing a
common parity extension `{e | parClass e % 2 = 0}` (`EquivVal`) so membership respects equality
while top-level syntactic identity distinguishes distinct unstratified abstracts.

## Main declarations

- `parClass`, `parClass_def`, `parClass_zero`, `parClass_one`, `parClass_of_gt_one`,
  `parClass_set_inj`: equivalence-class representative identifying `0` and `1`.
- `Val`, `SemTerm`, `SemFormula`: model values and partially evaluated syntactic abstracts.
- `toClass`, `toClass_par`, `toClass_strat`, `toClass_unstrat`, `toClass_eq_inl_extOf`:
  classification of values into extensional sets or unstratified syntax tags.
- `extOf`, `extOf_par`, `extOf_strat`, `extOf_unstrat`: membership extension of a `Val`.
- `IsUnstrat`, `isUnstrat_par`, `isUnstrat_strat`, `isUnstrat_unstrat`: unstratified-abstract
  discriminator.
- `eqVal`, `eqVal_def`, `eqVal_refl`, `memVal`, `memVal_def`, `memVal_par_iff`: equality and
  membership relations on `Val`.
- `EquivVal`, `equivVal_def`, `equivVal_refl`, `equivVal_symm`, `equivVal_trans`,
  `equivVal_isUnstrat`, `equivVal_extOf`, `equivVal_memVal`, `eqVal_of_equivVal`:
  extensional equivalence collapsing all unstratified values.
- `s3ExtClosed`, `s3ExtClosed_iff`, `s3ExtClosed_par`, `s3ExtClosed_unstrat`: invariance of
  extension membership across the `{0, 1}` class.
- `semTerm`, `semTerm_bvar`, `semTerm_param`, `semTerm_tfo`, `semFormula`, `semFormula_pred`,
  `semFormula_eq`, `semFormula_neg`, `semFormula_and`, `semFormula_or`, `semFormula_imp`,
  `semFormula_iff`, `semFormula_all`, `semFormula_ex`: partial evaluation inside abstracts.
- `s3EvalTerm`, `s3EvalTerm_bvar`, `s3EvalTerm_param`, `s3EvalTerm_tfo_def`,
  `s3EvalFormula`, `s3EvalFormula_pred_def`, `s3EvalFormula_eq`, `s3EvalFormula_neg`,
  `s3EvalFormula_and`, `s3EvalFormula_or`, `s3EvalFormula_imp`, `s3EvalFormula_iff`,
  `s3EvalFormula_all`, `s3EvalFormula_ex`, `s3EvalFormula_memAtom`: semantic evaluation.
-/

public section

namespace Papers.arxiv_2412_01414

universe u

section NFTRussellModel

variable {P : Type u} {ar : P → ℕ}

/-! ### Value Domain and Equivalence Relations -/

/-- Canonical representative collapsing parameters `0` and `1` into class `0`. -/
def parClass (n : ℕ) : ℕ := if n ≤ 1 then 0 else n

/-- Definitional expansion of `parClass`. -/
theorem parClass_def (n : ℕ) : parClass n = if n ≤ 1 then 0 else n := by rw [parClass]

/-- `parClass 0 = 0`. -/
theorem parClass_zero : parClass 0 = 0 := by simp [parClass]

/-- `parClass 1 = 0`. -/
theorem parClass_one : parClass 1 = 0 := by simp [parClass]

/-- Above `1`, `parClass` is the identity. -/
theorem parClass_of_gt_one {n : ℕ} (h : 1 < n) : parClass n = n := by
  simp only [parClass]
  split_ifs <;> omega

/-- Injectivity of `{e : ℕ | parClass e = c}` in `c` away from `c = 1` (actually for all `c`). -/
theorem parClass_set_inj {c₁ c₂ : ℕ}
    (h : {e : ℕ | parClass e = c₁} = {e : ℕ | parClass e = c₂}) : c₁ = c₂ := by
  by_cases h1 : c₁ = 1
  · subst h1
    have hemp : {e : ℕ | parClass e = 1} = ∅ := by
      ext e
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h; rw [parClass_def] at h; split_ifs at h; omega
    rw [hemp] at h
    by_contra hc
    have hc2 : parClass c₂ = c₂ := by simp only [parClass]; split_ifs <;> omega
    have hin : c₂ ∈ {e : ℕ | parClass e = c₂} := hc2
    rw [← h] at hin; exact hin
  · have hc1 : parClass c₁ = c₁ := by simp only [parClass]; split_ifs <;> omega
    have hin : c₁ ∈ {e : ℕ | parClass e = c₁} := hc1
    rw [h] at hin
    have hin' : parClass c₁ = c₂ := hin
    rw [hc1] at hin'; exact hin'

mutual
  /-- Semantic domain for the Russell-parameter non-congruence model. -/
  inductive Val (P : Type u) (ar : P → ℕ) : Type u
    | par (n : ℕ) : Val P ar
    | strat (S : Set ℕ) : Val P ar
    | unstrat (y : ℕ) (φ : SemFormula P ar) : Val P ar

  /-- Partially evaluated terms inside unstratified abstracts. -/
  inductive SemTerm (P : Type u) (ar : P → ℕ) : Type u
    | val (v : Val P ar) : SemTerm P ar
    | bvar (x : ℕ) : SemTerm P ar
    | tfo (x : ℕ) (φ : SemFormula P ar) : SemTerm P ar

  /-- Partially evaluated formulas inside unstratified abstracts. -/
  inductive SemFormula (P : Type u) (ar : P → ℕ) : Type u
    | pred (p : P) (args : Fin (ar p) → SemTerm P ar) : SemFormula P ar
    | eq (t₁ t₂ : SemTerm P ar) : SemFormula P ar
    | neg (φ : SemFormula P ar) : SemFormula P ar
    | and (φ ψ : SemFormula P ar) : SemFormula P ar
    | or (φ ψ : SemFormula P ar) : SemFormula P ar
    | imp (φ ψ : SemFormula P ar) : SemFormula P ar
    | iff (φ ψ : SemFormula P ar) : SemFormula P ar
    | all (x : ℕ) (φ : SemFormula P ar) : SemFormula P ar
    | ex (x : ℕ) (φ : SemFormula P ar) : SemFormula P ar
end

/-- Equality key separating extensional sets from tagged unstratified syntax. -/
def toClass : Val P ar → Sum (Set ℕ) (ℕ × SemFormula P ar)
  | .par d => Sum.inl {e | parClass e = parClass d}
  | .strat S => Sum.inl S
  | .unstrat y φ => Sum.inr (y, φ)

/-- Membership extension assigned to each `Val` element (even parity classes for `.unstrat`). -/
def extOf : Val P ar → Set ℕ
  | .par d => {e | parClass e = parClass d}
  | .strat S => S
  | .unstrat _ _ => {e | parClass e % 2 = 0}

/-- Discriminator identifying unstratified abstract values `.unstrat y φ`. -/
def IsUnstrat : Val P ar → Prop
  | .unstrat _ _ => True
  | _ => False

/-- Semantic equality relation on `Val`, determined by `toClass`. -/
def eqVal (u v : Val P ar) : Prop := toClass u = toClass v

/-- Semantic membership relation `u ∈ v` on `Val`. -/
def memVal (u v : Val P ar) : Prop :=
  ∃ c : ℕ, toClass u = Sum.inl {e | parClass e = c} ∧ c ∈ extOf v

/-- Equivalence relation collapsing all `.unstrat` values while keeping extensional sets exact. -/
def EquivVal (u v : Val P ar) : Prop :=
  toClass u = toClass v ∨ (IsUnstrat u ∧ IsUnstrat v)

/-- Extension-closure property requiring `1 ∈ extOf u ↔ 0 ∈ extOf u`. -/
def s3ExtClosed (u : Val P ar) : Prop :=
  (1 : ℕ) ∈ extOf u ↔ (0 : ℕ) ∈ extOf u

/-- Evaluation of `toClass` on `.par`. -/
theorem toClass_par (d : ℕ) :
    toClass (.par d : Val P ar) = Sum.inl {e | parClass e = parClass d} := by simp [toClass]

/-- Evaluation of `toClass` on `.strat`. -/
theorem toClass_strat (S : Set ℕ) : toClass (.strat S : Val P ar) = Sum.inl S := by simp [toClass]

/-- Evaluation of `toClass` on `.unstrat`. -/
theorem toClass_unstrat (y : ℕ) (φ : SemFormula P ar) :
    toClass (.unstrat y φ : Val P ar) = Sum.inr (y, φ) := by simp [toClass]

/-- Evaluation of `extOf` on `.par`. -/
theorem extOf_par (d : ℕ) :
    extOf (.par d : Val P ar) = {e | parClass e = parClass d} := by simp [extOf]

/-- Evaluation of `extOf` on `.strat`. -/
theorem extOf_strat (S : Set ℕ) : extOf (.strat S : Val P ar) = S := by simp [extOf]

/-- Evaluation of `extOf` on `.unstrat`. -/
theorem extOf_unstrat (y : ℕ) (φ : SemFormula P ar) :
    extOf (.unstrat y φ : Val P ar) = {e | parClass e % 2 = 0} := by simp [extOf]

/-- Non-unstratified values satisfy `toClass u = Sum.inl (extOf u)`. -/
theorem toClass_eq_inl_extOf {u : Val P ar} (hu : ¬ IsUnstrat u) :
    toClass u = Sum.inl (extOf u) := by
  cases u with
  | par _ | strat _ => rfl
  | unstrat _ _ => exact False.elim (hu trivial)

/-- Evaluation of `IsUnstrat` on `.par`. -/
theorem isUnstrat_par (d : ℕ) : ¬ IsUnstrat (.par d : Val P ar) := by
  simp [IsUnstrat]

/-- Evaluation of `IsUnstrat` on `.strat`. -/
theorem isUnstrat_strat (S : Set ℕ) : ¬ IsUnstrat (.strat S : Val P ar) := by
  simp [IsUnstrat]

/-- Evaluation of `IsUnstrat` on `.unstrat`. -/
theorem isUnstrat_unstrat (y : ℕ) (φ : SemFormula P ar) :
    IsUnstrat (.unstrat y φ : Val P ar) := trivial

/-- Unfolding characterization of `eqVal`. -/
theorem eqVal_def (u v : Val P ar) : eqVal u v ↔ toClass u = toClass v := Iff.rfl

/-- Reflexivity of `eqVal`. -/
theorem eqVal_refl (u : Val P ar) : eqVal u u := by simp [eqVal]

/-- Unfolding characterization of `memVal`. -/
theorem memVal_def (u v : Val P ar) :
    memVal u v ↔ ∃ c : ℕ, toClass u = Sum.inl {e | parClass e = c} ∧ c ∈ extOf v := Iff.rfl

/-- Unfolding characterization of `EquivVal`. -/
theorem equivVal_def (u v : Val P ar) :
    EquivVal u v ↔ toClass u = toClass v ∨ (IsUnstrat u ∧ IsUnstrat v) := Iff.rfl

/-- Unfolding characterization of `s3ExtClosed`. -/
theorem s3ExtClosed_iff (u : Val P ar) :
    s3ExtClosed u ↔ ((1 : ℕ) ∈ extOf u ↔ (0 : ℕ) ∈ extOf u) := Iff.rfl

/-- Reflexivity of `EquivVal`. -/
theorem equivVal_refl (u : Val P ar) : EquivVal u u := Or.inl rfl

/-- Symmetry of `EquivVal`. -/
theorem equivVal_symm {u v : Val P ar} (h : EquivVal u v) : EquivVal v u :=
  h.elim (fun h ↦ Or.inl h.symm) (fun ⟨hu, hv⟩ ↦ Or.inr ⟨hv, hu⟩)

/-- `EquivVal` preserves `IsUnstrat`. -/
theorem equivVal_isUnstrat {u v : Val P ar} (h : EquivVal u v) :
    IsUnstrat u ↔ IsUnstrat v := by
  rcases h with h | ⟨hu, hv⟩
  · cases u <;> cases v <;> simp_all [toClass, IsUnstrat]
  · exact iff_of_true hu hv

/-- Transitivity of `EquivVal`. -/
theorem equivVal_trans {u v w : Val P ar}
    (h₁ : EquivVal u v) (h₂ : EquivVal v w) : EquivVal u w := by
  rcases h₁ with h₁ | ⟨hu, hv⟩
  · rcases h₂ with h₂ | ⟨hv, hw⟩
    · exact Or.inl (h₁.trans h₂)
    · exact Or.inr ⟨(equivVal_isUnstrat (Or.inl h₁)).mpr hv, hw⟩
  · rcases h₂ with h₂ | ⟨_, hw⟩
    · exact Or.inr ⟨hu, (equivVal_isUnstrat (Or.inl h₂)).mp hv⟩
    · exact Or.inr ⟨hu, hw⟩

/-- `EquivVal` preserves `extOf`. -/
theorem equivVal_extOf {u v : Val P ar} (h : EquivVal u v) : extOf u = extOf v := by
  rcases h with h | ⟨hu, hv⟩
  · cases u <;> cases v <;> simp_all [toClass, extOf]
  · cases u <;> cases v <;> simp_all [IsUnstrat, extOf]

/-- `memVal` is invariant under `EquivVal` in both arguments. -/
theorem equivVal_memVal {u₁ u₂ v₁ v₂ : Val P ar}
    (hu : EquivVal u₁ u₂) (hv : EquivVal v₁ v₂) : memVal u₁ v₁ ↔ memVal u₂ v₂ := by
  have hext := equivVal_extOf hv
  rcases hu with hu | ⟨hu1, hu2⟩
  · simp [memVal, hu, hext]
  · cases u₁ <;> cases u₂ <;> simp_all [IsUnstrat, memVal, toClass]

/-- `eqVal` is invariant under `EquivVal` when the target values are not `.unstrat`. -/
theorem eqVal_of_equivVal {u₁ u₂ v₁ v₂ : Val P ar}
    (h₁ : EquivVal u₁ v₁) (h₂ : EquivVal u₂ v₂)
    (hnu₁ : ¬ IsUnstrat v₁) (hnu₂ : ¬ IsUnstrat v₂) :
    eqVal u₁ u₂ ↔ eqVal v₁ v₂ := by
  have hc₁ : toClass u₁ = toClass v₁ := by
    rcases h₁ with h | ⟨_, h⟩
    · exact h
    · exact False.elim (hnu₁ h)
  have hc₂ : toClass u₂ = toClass v₂ := by
    rcases h₂ with h | ⟨_, h⟩
    · exact h
    · exact False.elim (hnu₂ h)
  simp [eqVal, hc₁, hc₂]

/-- Membership of `.par d` in `v` holds iff `parClass d ∈ extOf v`. -/
theorem memVal_par_iff (d : ℕ) (v : Val P ar) :
    memVal (.par d) v ↔ parClass d ∈ extOf v := by
  constructor
  · rintro ⟨c, hc, hmem⟩
    simp only [toClass, Sum.inl.injEq] at hc
    rw [parClass_set_inj hc]; exact hmem
  · exact fun h ↦ ⟨parClass d, rfl, h⟩

/-- Parameter values satisfy `s3ExtClosed`. -/
theorem s3ExtClosed_par (d : ℕ) : s3ExtClosed (.par d : Val P ar) := by
  simp [s3ExtClosed, extOf, parClass]

/-- Unstratified abstract values satisfy `s3ExtClosed`. -/
theorem s3ExtClosed_unstrat (y : ℕ) (φ : SemFormula P ar) :
    s3ExtClosed (.unstrat y φ) := by
  simp [s3ExtClosed, extOf, parClass]

/-! ### Semantic Evaluation (`semTerm` / `semFormula` and `s3EvalTerm` / `s3EvalFormula`) -/

mutual
  /-- Partial evaluation of a term replacing parameters and non-bound variables with `Val`s. -/
  def semTerm (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar) :
      TFOTerm P ar → SemTerm P ar
    | .bvar x => if x ∈ bound then .bvar x else .val (env x)
    | .param a => .val (.par (ρ a))
    | .tfo x φ => .tfo x (semFormula (insert x bound) ρ env φ)

  /-- Partial evaluation of a formula replacing parameters and non-bound variables with `Val`s. -/
  def semFormula (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar) :
      TFOFormula P ar → SemFormula P ar
    | .pred p args => .pred p fun i ↦ semTerm bound ρ env (args i)
    | .eq t₁ t₂ => .eq (semTerm bound ρ env t₁) (semTerm bound ρ env t₂)
    | .neg φ => .neg (semFormula bound ρ env φ)
    | .and φ ψ => .and (semFormula bound ρ env φ) (semFormula bound ρ env ψ)
    | .or φ ψ => .or (semFormula bound ρ env φ) (semFormula bound ρ env ψ)
    | .imp φ ψ => .imp (semFormula bound ρ env φ) (semFormula bound ρ env ψ)
    | .iff φ ψ => .iff (semFormula bound ρ env φ) (semFormula bound ρ env ψ)
    | .all x φ => .all x (semFormula (insert x bound) ρ env φ)
    | .ex x φ => .ex x (semFormula (insert x bound) ρ env φ)
end

/-- Equation lemma for `semTerm` on `.bvar`. -/
theorem semTerm_bvar (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x : ℕ) :
    semTerm bound ρ env (.bvar x) = if x ∈ bound then .bvar x else .val (env x) := by
  rw [semTerm.eq_1]

/-- Equation lemma for `semTerm` on `.param`. -/
theorem semTerm_param (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (a : ℕ) :
    semTerm bound ρ env (.param a) = .val (.par (ρ a)) := by
  rw [semTerm.eq_2]

/-- Equation lemma for `semTerm` on `.tfo`. -/
theorem semTerm_tfo (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (x : ℕ) (φ : TFOFormula P ar) :
    semTerm bound ρ env (.tfo x φ) = .tfo x (semFormula (insert x bound) ρ env φ) := by
  rw [semTerm.eq_3]

/-- Equation lemma for `semFormula` on `.pred`. -/
theorem semFormula_pred (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (p : P) (args : Fin (ar p) → TFOTerm P ar) :
    semFormula bound ρ env (.pred p args) = .pred p fun i ↦ semTerm bound ρ env (args i) := by
  rw [semFormula.eq_1]

/-- Equation lemma for `semFormula` on `.eq`. -/
theorem semFormula_eq (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (t₁ t₂ : TFOTerm P ar) :
    semFormula bound ρ env (.eq t₁ t₂) =
      .eq (semTerm bound ρ env t₁) (semTerm bound ρ env t₂) := by
  rw [semFormula.eq_2]

/-- Equation lemma for `semFormula` on `.neg`. -/
theorem semFormula_neg (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (φ : TFOFormula P ar) :
    semFormula bound ρ env (.neg φ) = .neg (semFormula bound ρ env φ) := by
  rw [semFormula.eq_3]

/-- Equation lemma for `semFormula` on `.and`. -/
theorem semFormula_and (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (φ ψ : TFOFormula P ar) :
    semFormula bound ρ env (.and φ ψ) =
      .and (semFormula bound ρ env φ) (semFormula bound ρ env ψ) := by
  rw [semFormula.eq_4]

/-- Equation lemma for `semFormula` on `.or`. -/
theorem semFormula_or (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (φ ψ : TFOFormula P ar) :
    semFormula bound ρ env (.or φ ψ) =
      .or (semFormula bound ρ env φ) (semFormula bound ρ env ψ) := by
  rw [semFormula.eq_5]

/-- Equation lemma for `semFormula` on `.imp`. -/
theorem semFormula_imp (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (φ ψ : TFOFormula P ar) :
    semFormula bound ρ env (.imp φ ψ) =
      .imp (semFormula bound ρ env φ) (semFormula bound ρ env ψ) := by
  rw [semFormula.eq_6]

/-- Equation lemma for `semFormula` on `.iff`. -/
theorem semFormula_iff (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (φ ψ : TFOFormula P ar) :
    semFormula bound ρ env (.iff φ ψ) =
      .iff (semFormula bound ρ env φ) (semFormula bound ρ env ψ) := by
  rw [semFormula.eq_7]

/-- Equation lemma for `semFormula` on `.all`. -/
theorem semFormula_all (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (x : ℕ) (φ : TFOFormula P ar) :
    semFormula bound ρ env (.all x φ) = .all x (semFormula (insert x bound) ρ env φ) := by
  rw [semFormula.eq_8]

/-- Equation lemma for `semFormula` on `.ex`. -/
theorem semFormula_ex (bound : Finset ℕ) (ρ : ℕ → ℕ) (env : ℕ → Val P ar)
    (x : ℕ) (φ : TFOFormula P ar) :
    semFormula bound ρ env (.ex x φ) = .ex x (semFormula (insert x bound) ρ env φ) := by
  rw [semFormula.eq_9]

mutual
  private noncomputable def s3EvalTermAux (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) : TFOTerm P ar → Val P ar
    | .bvar x => env x
    | .param a => .par (ρ a)
    | .tfo y φ =>
      @ite _ (IsStratTfoBody memPred hmem y φ ∧
          ∀ z ∈ freeBVarsTerm (.tfo y φ), ¬ IsUnstrat (env z))
        (Classical.propDecidable _)
        (.strat {d |
          (s3EvalFormulaAux memPred hmem ρ (Function.update env y (.par d)) φ).down = true})
        (.unstrat y (semFormula {y} ρ env φ))

  private noncomputable def s3EvalFormulaAux (memPred : P) (hmem : ar memPred = 2)
      (ρ : ℕ → ℕ) (env : ℕ → Val P ar) : TFOFormula P ar → ULift.{u, 0} Bool
    | .pred p args =>
      ⟨@dite Bool (p = memPred) (Classical.propDecidable _)
        (fun hp ↦ @decide (memVal
          (s3EvalTermAux memPred hmem ρ env
            (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 0)))
          (s3EvalTermAux memPred hmem ρ env
            (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1))))
          (Classical.propDecidable _))
        (fun _ ↦ false)⟩
    | .eq t₁ t₂ =>
      ⟨@decide (eqVal (s3EvalTermAux memPred hmem ρ env t₁)
          (s3EvalTermAux memPred hmem ρ env t₂)) (Classical.propDecidable _)⟩
    | .neg φ => ⟨!(s3EvalFormulaAux memPred hmem ρ env φ).down⟩
    | .and φ ψ =>
      ⟨(s3EvalFormulaAux memPred hmem ρ env φ).down &&
        (s3EvalFormulaAux memPred hmem ρ env ψ).down⟩
    | .or φ ψ =>
      ⟨(s3EvalFormulaAux memPred hmem ρ env φ).down ||
        (s3EvalFormulaAux memPred hmem ρ env ψ).down⟩
    | .imp φ ψ =>
      ⟨!(s3EvalFormulaAux memPred hmem ρ env φ).down ||
        (s3EvalFormulaAux memPred hmem ρ env ψ).down⟩
    | .iff φ ψ =>
      ⟨(s3EvalFormulaAux memPred hmem ρ env φ).down ==
        (s3EvalFormulaAux memPred hmem ρ env ψ).down⟩
    | .all x φ =>
      ⟨@decide (∀ d : ℕ,
          (s3EvalFormulaAux memPred hmem ρ (Function.update env x (.par d)) φ).down = true)
        (Classical.propDecidable _)⟩
    | .ex x φ =>
      ⟨@decide (∃ d : ℕ,
          (s3EvalFormulaAux memPred hmem ρ (Function.update env x (.par d)) φ).down = true)
        (Classical.propDecidable _)⟩
end

/-- Term evaluation in the Russell-parameter non-congruence model. -/
noncomputable def s3EvalTerm (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (t : TFOTerm P ar) : Val P ar :=
  s3EvalTermAux memPred hmem ρ env t

/-- Formula evaluation in the Russell-parameter non-congruence model. -/
noncomputable def s3EvalFormula (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (φ : TFOFormula P ar) : Prop :=
  (s3EvalFormulaAux memPred hmem ρ env φ).down = true

/-- Equation lemma for `s3EvalTerm` on `.bvar`. -/
theorem s3EvalTerm_bvar (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x : ℕ) :
    s3EvalTerm memPred hmem ρ env (.bvar x) = env x := by
  rw [s3EvalTerm, s3EvalTermAux.eq_1]

/-- Equation lemma for `s3EvalTerm` on `.param`. -/
theorem s3EvalTerm_param (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (a : ℕ) :
    s3EvalTerm memPred hmem ρ env (.param a) = .par (ρ a) := by
  rw [s3EvalTerm, s3EvalTermAux.eq_2]

/-- Equation lemma for `s3EvalTerm` on `.tfo`. -/
theorem s3EvalTerm_tfo_def (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (y : ℕ) (φ : TFOFormula P ar) :
    s3EvalTerm memPred hmem ρ env (.tfo y φ) =
      @ite _ (IsStratTfoBody memPred hmem y φ ∧
          ∀ z ∈ freeBVarsTerm (.tfo y φ), ¬ IsUnstrat (env z))
        (Classical.propDecidable _)
        (.strat {d | s3EvalFormula memPred hmem ρ (Function.update env y (.par d)) φ})
        (.unstrat y (semFormula {y} ρ env φ)) := by
  rw [s3EvalTerm, s3EvalTermAux.eq_3]
  rfl

/-- Evaluation of `s3EvalFormula` on `.pred`. -/
theorem s3EvalFormula_pred_def (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (p : P) (args : Fin (ar p) → TFOTerm P ar) :
    s3EvalFormula memPred hmem ρ env (.pred p args) =
      @dite _ (p = memPred) (Classical.propDecidable _)
        (fun hp ↦ memVal
          (s3EvalTerm memPred hmem ρ env
            (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 0)))
          (s3EvalTerm memPred hmem ρ env
            (args (Fin.cast (hmem.symm.trans (congrArg ar hp.symm)) 1))))
        (fun _ ↦ False) := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_1]
  dsimp only
  split_ifs with hp
  · simp [s3EvalTerm, decide_eq_true_eq]
  · simp

/-- Equation lemma for `s3EvalFormula` on `.eq`. -/
theorem s3EvalFormula_eq (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (t₁ t₂ : TFOTerm P ar) :
    s3EvalFormula memPred hmem ρ env (.eq t₁ t₂) ↔
      eqVal (s3EvalTerm memPred hmem ρ env t₁) (s3EvalTerm memPred hmem ρ env t₂) := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_2]
  simp [s3EvalTerm, decide_eq_true_eq]

/-- Equation lemma for `s3EvalFormula` on `.neg`. -/
theorem s3EvalFormula_neg (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (φ : TFOFormula P ar) :
    s3EvalFormula memPred hmem ρ env (.neg φ) ↔ ¬ s3EvalFormula memPred hmem ρ env φ := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_3]
  simp [s3EvalFormula]

/-- Equation lemma for `s3EvalFormula` on `.and`. -/
theorem s3EvalFormula_and (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (φ ψ : TFOFormula P ar) :
    s3EvalFormula memPred hmem ρ env (.and φ ψ) ↔
      s3EvalFormula memPred hmem ρ env φ ∧ s3EvalFormula memPred hmem ρ env ψ := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_4]
  simp [s3EvalFormula]

/-- Equation lemma for `s3EvalFormula` on `.or`. -/
theorem s3EvalFormula_or (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (φ ψ : TFOFormula P ar) :
    s3EvalFormula memPred hmem ρ env (.or φ ψ) ↔
      s3EvalFormula memPred hmem ρ env φ ∨ s3EvalFormula memPred hmem ρ env ψ := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_5]
  simp [s3EvalFormula]

/-- Equation lemma for `s3EvalFormula` on `.imp`. -/
theorem s3EvalFormula_imp (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (φ ψ : TFOFormula P ar) :
    s3EvalFormula memPred hmem ρ env (.imp φ ψ) ↔
      (s3EvalFormula memPred hmem ρ env φ → s3EvalFormula memPred hmem ρ env ψ) := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_6]
  dsimp only [s3EvalFormula]
  cases (s3EvalFormulaAux memPred hmem ρ env φ).down <;>
    cases (s3EvalFormulaAux memPred hmem ρ env ψ).down <;> simp

/-- Equation lemma for `s3EvalFormula` on `.iff`. -/
theorem s3EvalFormula_iff (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (φ ψ : TFOFormula P ar) :
    s3EvalFormula memPred hmem ρ env (.iff φ ψ) ↔
      (s3EvalFormula memPred hmem ρ env φ ↔ s3EvalFormula memPred hmem ρ env ψ) := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_7]
  dsimp only [s3EvalFormula]
  cases (s3EvalFormulaAux memPred hmem ρ env φ).down <;>
    cases (s3EvalFormulaAux memPred hmem ρ env ψ).down <;> simp

/-- Equation lemma for `s3EvalFormula` on `.all`. -/
theorem s3EvalFormula_all (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x : ℕ) (φ : TFOFormula P ar) :
    s3EvalFormula memPred hmem ρ env (.all x φ) ↔
      ∀ d : ℕ, s3EvalFormula memPred hmem ρ (Function.update env x (.par d)) φ := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_8]
  simp [s3EvalFormula, decide_eq_true_eq]

/-- Equation lemma for `s3EvalFormula` on `.ex`. -/
theorem s3EvalFormula_ex (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (x : ℕ) (φ : TFOFormula P ar) :
    s3EvalFormula memPred hmem ρ env (.ex x φ) ↔
      ∃ d : ℕ, s3EvalFormula memPred hmem ρ (Function.update env x (.par d)) φ := by
  rw [s3EvalFormula, s3EvalFormulaAux.eq_9]
  simp [s3EvalFormula, decide_eq_true_eq]

/-- Evaluation of `s3EvalFormula` on `memAtom`. -/
theorem s3EvalFormula_memAtom (memPred : P) (hmem : ar memPred = 2)
    (ρ : ℕ → ℕ) (env : ℕ → Val P ar) (t₁ t₂ : TFOTerm P ar) :
    s3EvalFormula memPred hmem ρ env (memAtom memPred hmem t₁ t₂) ↔
      memVal (s3EvalTerm memPred hmem ρ env t₁) (s3EvalTerm memPred hmem ρ env t₂) := by
  rw [memAtom_def, s3EvalFormula_pred_def, dite_eq_left rfl]
  simp

end NFTRussellModel

end Papers.arxiv_2412_01414
