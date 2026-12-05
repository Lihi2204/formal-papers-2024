module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitor Greati, Giuseppe Greco, Sérgio
   Marcelino, Alessandra Palmigiano, Umberto Rivieccio, "Generating proof systems for
   three-valued propositional logics", arXiv:2401.03274, https://arxiv.org/abs/2401.03274v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03274.MultipleConclusion

import Mathlib.Data.Fintype.Pi

/-!
# Axiomatizing Monadic Three-Valued Matrices and Streamlining Set-Set Calculi

Formalizes Section 5.1 (`MultipleConclusionCalculi.tex`, lines 717–1122 and 1339–1370) of
Greati, Greco, Marcelino, Palmigiano, and Rivieccio (`arXiv:2401.03274v1`) under standard Lean
axioms: discriminator configurations, truth-value characterization,
monadicity and non-monadicity examples, the calculus $\mathsf{R}_{\mathbb{M}}$ with soundness and
$\{p, S(p)\}$-analytic completeness (`\label{def:monadiccalc}`–`\label{the:completeness}`),
streamlining `(S1)`–`(S5')`, and the two-designated-values dual.

Item `(S5)` of Theorem `\label{the:streamlining}` (`arXiv:2401.03274v1`, lines 1093–1100)
quantifies only over $\sigma : P \to \mathrm{subf}(\Delta)$;
`streamlineS5_removeAnalyticDerivable` states the sharp repaired condition `(S5')` over all
$\sigma : P \to L.\mathrm{Term}\,P$ (see `Papers/arxiv_2401_03274/README.md`,
`## Formalization Notes`).
-/

public section

universe u v w

namespace Papers.arxiv_2401_03274

open FirstOrder FirstOrder.Language MatrixLogic

/-! ### Three-Valued Discriminator Configurations and Truth-Value Characterization -/

section Discriminators
variable {L : Language.{u, v}} {A : Type*} [L.Structure A] [Nonempty A]

/-- Designated unary discriminators $\Omega_x(p) \subseteq \{p, S(p)\}$ of a truth value `x`. -/
@[expose] def desSeps (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit) (x : A) :
    Set (L.Term Unit) :=
  {θ | (x = d ∧ θ = Term.var ()) ∨ (x ≠ d ∧ θ ∈ ({Term.var (), sep} : Set (L.Term Unit)) ∧
    θ.realize (fun _ ↦ x) ∈ M.designated)}

/-- Undesignated unary discriminators $\mho_x(p) \subseteq \{p, S(p)\}$ of a truth value `x`. -/
@[expose] def ndesSeps (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit) (x : A) :
    Set (L.Term Unit) :=
  {θ | x ≠ d ∧ θ ∈ ({Term.var (), sep} : Set (L.Term Unit)) ∧
    θ.realize (fun _ ↦ x) ∉ M.designated}

/-- Membership characterization for `desSeps`. -/
@[simp, grind =] theorem mem_desSeps_iff (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (x : A) (θ : L.Term Unit) : θ ∈ desSeps M d sep x ↔ (x = d ∧ θ = Term.var ()) ∨
      (x ≠ d ∧ θ ∈ ({Term.var (), sep} : Set (L.Term Unit)) ∧
        θ.realize (fun _ ↦ x) ∈ M.designated) := Iff.rfl

/-- Membership characterization for `ndesSeps`. -/
@[simp, grind =] theorem mem_ndesSeps_iff (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (x : A) (θ : L.Term Unit) : θ ∈ ndesSeps M d sep x ↔ x ≠ d ∧
      θ ∈ ({Term.var (), sep} : Set (L.Term Unit)) ∧ θ.realize (fun _ ↦ x) ∉ M.designated :=
  Iff.rfl

/-- At the designated value `d`, `desSeps M d sep d = {Term.var ()}`. -/
@[simp] theorem desSeps_self (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit) :
    desSeps M d sep d = {Term.var ()} := by ext θ; simp

/-- At the designated value `d`, `ndesSeps M d sep d = ∅`. -/
@[simp] theorem ndesSeps_self (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit) :
    ndesSeps M d sep d = ∅ := by ext θ; simp

private theorem desSeps_subset (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit) (x : A) :
    desSeps M d sep x ⊆ {Term.var (), sep} := by
  rintro θ (⟨_, rfl⟩ | ⟨_, hθ, _⟩); exacts [Set.mem_insert _ _, hθ]

private theorem ndesSeps_subset (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit) (x : A) :
    ndesSeps M d sep x ⊆ {Term.var (), sep} := fun _ h ↦ h.2.1

/-- Left discriminator configuration when `sep` designates `u₁` and refutes `u₂`. -/
theorem seps_config_left {M : LogicalMatrix L A} {d u₁ u₂ : A} {sep : L.Term Unit}
    (hD : M.designated = {d}) (hu₁ : u₁ ≠ d) (hu₂ : u₂ ≠ d)
    (hs₁ : sep.realize (fun _ ↦ u₁) ∈ M.designated)
    (hs₂ : sep.realize (fun _ ↦ u₂) ∉ M.designated) :
    desSeps M d sep d = {Term.var ()} ∧ ndesSeps M d sep d = ∅ ∧
      desSeps M d sep u₁ = {sep} ∧ ndesSeps M d sep u₁ = {Term.var ()} ∧
      desSeps M d sep u₂ = ∅ ∧ ndesSeps M d sep u₂ = {Term.var (), sep} := by
  have hv {x} (hx : x ≠ d) : (Term.var () : L.Term Unit).realize (fun _ ↦ x) ∉ M.designated :=
    by simp [hD, hx]
  refine ⟨desSeps_self M d sep, ndesSeps_self M d sep, ?_, ?_, ?_, ?_⟩ <;> ext θ <;>
    simp only [mem_desSeps_iff, mem_ndesSeps_iff, hu₁, hu₂, false_and, ne_eq, not_false_eq_true,
      true_and, false_or, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false]
  · exact ⟨fun ⟨h, hd⟩ ↦ h.resolve_left fun e ↦ hv hu₁ (e ▸ hd), fun e ↦ ⟨Or.inr e, e ▸ hs₁⟩⟩
  · exact ⟨fun ⟨h, hn⟩ ↦ h.resolve_right fun e ↦ hn (e ▸ hs₁), fun e ↦ ⟨Or.inl e, e ▸ hv hu₁⟩⟩
  · rintro ⟨rfl | rfl, hd⟩; exacts [hv hu₂ hd, hs₂ hd]
  · exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun e ↦ e ▸ hv hu₂) fun e ↦ e ▸ hs₂⟩⟩

/-- Right discriminator configuration when `sep` designates `u₂` and refutes `u₁`. -/
theorem seps_config_right {M : LogicalMatrix L A} {d u₁ u₂ : A} {sep : L.Term Unit}
    (hD : M.designated = {d}) (hu₁ : u₁ ≠ d) (hu₂ : u₂ ≠ d)
    (hs₂ : sep.realize (fun _ ↦ u₂) ∈ M.designated)
    (hs₁ : sep.realize (fun _ ↦ u₁) ∉ M.designated) :
    desSeps M d sep d = {Term.var ()} ∧ ndesSeps M d sep d = ∅ ∧
      desSeps M d sep u₁ = ∅ ∧ ndesSeps M d sep u₁ = {Term.var (), sep} ∧
      desSeps M d sep u₂ = {sep} ∧ ndesSeps M d sep u₂ = {Term.var ()} :=
  let ⟨h1, h2, h3, h4, h5, h6⟩ := seps_config_left hD hu₂ hu₁ hs₂ hs₁; ⟨h1, h2, h5, h6, h3, h4⟩
end Discriminators

private theorem fin3_triple_univ {d u₁ u₂ : Fin 3} (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ) :
    d ≠ u₁ ∧ d ≠ u₂ ∧ u₁ ≠ u₂ ∧ (∀ z : Fin 3, z = d ∨ z = u₁ ∨ z = u₂) ∧
      ∀ z : Fin 3, z ≠ d ↔ z ∈ ({u₁, u₂} : Set (Fin 3)) := by
  have hmem (z : Fin 3) : z = d ∨ z = u₁ ∨ z = u₂ := by
    simpa [Set.mem_insert_iff] using (hU.symm ▸ Set.mem_univ z : z ∈ ({d, u₁, u₂} : Set (Fin 3)))
  refine ⟨?_, ?_, ?_, hmem, ?_⟩ <;> revert hmem <;>
    fin_cases d <;> fin_cases u₁ <;> fin_cases u₂ <;> decide

/-- Characterization of each truth value in a monadic three-valued matrix with `D = {d}`. -/
theorem realize_eq_iff_desSeps_ndesSeps {L : Language.{u, v}} {P : Type w} [L.Structure (Fin 3)]
    {M : LogicalMatrix L (Fin 3)} {d u₁ u₂ : Fin 3} {sep : L.Term Unit}
    (hD : M.designated = {d}) (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ)
    (hsep : M.IsSeparator sep u₁ u₂) (v : P → Fin 3) (x : Fin 3) (φ : L.Term P) :
    φ.realize v = x ↔ (∀ θ ∈ desSeps M d sep x, (θ.applyUnary φ).realize v = d) ∧
      (∀ θ ∈ ndesSeps M d sep x, (θ.applyUnary φ).realize v ∈ ({u₁, u₂} : Set (Fin 3))) := by
  obtain ⟨_, _, _, _, hcompl⟩ := fin3_triple_univ hU; refine ⟨?_, fun ⟨hpos, hneg⟩ ↦ ?_⟩
  · rintro rfl; by_cases hx : φ.realize v = d
    · rw [hx, desSeps_self, ndesSeps_self]; simp [hx]
    · refine ⟨fun θ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
      · have hd := (((mem_desSeps_iff M d sep _ θ).mp hθ).resolve_left fun h ↦ hx h.1).2.2
        rw [hD, Set.mem_singleton_iff] at hd
        simpa [Term.realize_applyUnary] using hd
      · have hnd := ((mem_ndesSeps_iff M d sep _ θ).mp hθ).2.2
        rw [Term.realize_applyUnary]
        exact (hcompl _).mp fun he ↦ hnd (by simp [hD, he])
  · by_contra hne; by_cases hx : x = d
    · subst hx; exact hne (by simpa [Term.applyUnary_var] using hpos (Term.var ()) (by simp))
    · by_cases hy : φ.realize v = d
      · have hm := hneg (Term.var ()) ⟨hx, Set.mem_insert _ _, by simp [hD, hx]⟩
        rw [Term.applyUnary_var, hy] at hm; exact (hcompl d).mpr hm rfl
      · have hs_xy : M.IsSeparator sep x (φ.realize v) := by
          rcases (hcompl x).mp hx with rfl | rfl <;> rcases (hcompl _).mp hy with h1 | h1
          exacts [False.elim (hne h1), h1 ▸ hsep, h1 ▸ hsep.symm, False.elim (hne h1)]
        rcases hs_xy with ⟨hsx, hsy⟩ | ⟨hsy, hsx⟩
        · have hd := hpos sep (Or.inr ⟨hx, Set.mem_insert_of_mem _ (Set.mem_singleton _), hsx⟩)
          rw [Term.realize_applyUnary] at hd; exact hsy (hD ▸ Set.mem_singleton_iff.mpr hd)
        · have hu := hneg sep ⟨hx, Set.mem_insert_of_mem _ (Set.mem_singleton _), hsx⟩
          rw [Term.realize_applyUnary] at hu
          exact (hcompl _).mpr hu (Set.mem_singleton_iff.mp (hD ▸ hsy))

/-- Monadicity of a three-valued matrix with `M.designated = {d}` reduces to one separator. -/
theorem isMonadic_iff_exists_separator {L : Language.{u, v}} [L.Structure (Fin 3)]
    {M : LogicalMatrix L (Fin 3)} {d u₁ u₂ : Fin 3} (hD : M.designated = {d})
    (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ) :
    (∀ sep : L.Term Unit, M.IsSeparator sep u₁ u₂ → M.Separates {Term.var (), sep}) ∧
      (M.IsMonadic ↔ ∃ sep : L.Term Unit, M.IsSeparator sep u₁ u₂) := by
  obtain ⟨_, _, hu₁u₂, _, hcompl⟩ := fin3_triple_univ hU
  have hfull (sep) (hsep : M.IsSeparator sep u₁ u₂) : M.Separates {Term.var (), sep} :=
    fun x y hxy ↦ if hxd : x = d then hxd ▸ ⟨Term.var (), Set.mem_insert _ _,
        Or.inl ⟨by simp [hD], by simp [hD, Ne.symm (hxd ▸ hxy)]⟩⟩
      else if hyd : y = d then hyd ▸ ⟨Term.var (), Set.mem_insert _ _,
        Or.inr ⟨by simp [hD], by simp [hD, hxd]⟩⟩
      else ⟨sep, Set.mem_insert_of_mem _ (Set.mem_singleton _), by
        rcases (hcompl x).mp hxd with rfl | rfl <;> rcases (hcompl y).mp hyd with rfl | rfl
        exacts [False.elim (hxy rfl), hsep, hsep.symm, False.elim (hxy rfl)]⟩
  exact ⟨hfull, ⟨fun hmon ↦ let ⟨sep, _, hsep⟩ := hmon hu₁u₂; ⟨sep, hsep⟩,
    fun ⟨sep, hsep⟩ ↦ (hfull sep hsep).isMonadic⟩⟩

private theorem neg_desOne_eval {tag : ThreeValLogicTag} (hD : logicDesignated tag = desOne)
    (hs : hasUnarySym tag .neg = true) (hz : evalUnarySym tag .neg valZero = valOne)
    (hh : evalUnarySym tag .neg valHalf ≠ valOne) :
    let φ := mkUnaryTerm .neg hs (Term.var ())
    (logicMatrix tag).designated = {valOne} ∧ φ.realize (fun _ ↦ valZero) ∈
      (logicMatrix tag).designated ∧ φ.realize (fun _ ↦ valHalf) ∉ (logicMatrix tag).designated :=
  ⟨by simp [hD, desOne_def],
   by simpa only [realize_mkUnaryTerm, Term.realize_var, logicMatrix_designated, hD,
     mem_desOne_iff] using hz,
   by simpa only [realize_mkUnaryTerm, Term.realize_var, logicMatrix_designated, hD,
     mem_desOne_iff] using hh⟩

/-- Discriminator tables for Łukasiewicz negation (`desOne` and `desTwo`) and Gödel negation. -/
theorem lukAndGodelDisc_tables :
    (let M := logicMatrix .lukNegFrag
     let negP := mkUnaryTerm (tag := .lukNegFrag) .neg (by decide) (Term.var ())
     desSeps M valOne negP valZero = {negP} ∧ ndesSeps M valOne negP valZero = {Term.var ()} ∧
       desSeps M valOne negP valHalf = ∅ ∧ ndesSeps M valOne negP valHalf = {Term.var (), negP} ∧
       desSeps M valOne negP valOne = {Term.var ()} ∧ ndesSeps M valOne negP valOne = ∅) ∧
    (let M₂ := (logicMatrix .lp).compl
     let negP := mkUnaryTerm (tag := .lp) .neg (by decide) (Term.var ())
     ndesSeps M₂ valZero negP valZero = ∅ ∧ desSeps M₂ valZero negP valZero = {Term.var ()} ∧
       ndesSeps M₂ valZero negP valHalf = {Term.var (), negP} ∧
       desSeps M₂ valZero negP valHalf = ∅ ∧ ndesSeps M₂ valZero negP valOne = {Term.var ()} ∧
       desSeps M₂ valZero negP valOne = {negP}) ∧
    (let M := logicMatrix .godelNegFrag
     let negP := mkUnaryTerm (tag := .godelNegFrag) .neg (by decide) (Term.var ())
     desSeps M valOne negP valZero = {negP} ∧ ndesSeps M valOne negP valZero = {Term.var ()} ∧
       desSeps M valOne negP valHalf = ∅ ∧ ndesSeps M valOne negP valHalf = {Term.var (), negP} ∧
       desSeps M valOne negP valOne = {Term.var ()} ∧ ndesSeps M valOne negP valOne = ∅) := by
  dsimp only
  obtain ⟨hDL, hzL, hhL⟩ := neg_desOne_eval logicDesignated_lukNegFrag (by decide) rfl (by decide)
  obtain ⟨hDG, hzG, hhG⟩ :=
    neg_desOne_eval logicDesignated_godelNegFrag (by decide) rfl (by decide)
  have hL := seps_config_left hDL (by decide) (by decide) hzL hhL
  have hG := seps_config_left hDG (by decide) (by decide) hzG hhG
  have hD₂ : (logicMatrix .lp).compl.designated = {valZero} := by
    ext x; simp only [LogicalMatrix.compl_designated, logicMatrix_designated, logicDesignated_lp,
      Set.mem_compl_iff, notMem_desTwo_iff, Set.mem_singleton_iff]
  have hLP := seps_config_left (M := (logicMatrix .lp).compl) (d := valZero) (u₁ := valOne)
    (u₂ := valHalf) (sep := mkUnaryTerm .neg (by decide) (Term.var ())) hD₂ (by decide)
    (by decide)
    (by rw [realize_mkUnaryTerm, Term.realize_var, hD₂, Set.mem_singleton_iff]; decide)
    (by rw [realize_mkUnaryTerm, Term.realize_var, hD₂, Set.mem_singleton_iff]; decide)
  exact ⟨⟨hL.2.2.1, hL.2.2.2.1, hL.2.2.2.2.1, hL.2.2.2.2.2, hL.1, hL.2.1⟩,
    ⟨hLP.2.1, hLP.1, hLP.2.2.2.2.2, hLP.2.2.2.2.1, hLP.2.2.2.1, hLP.2.2.1⟩,
    ⟨hG.2.2.1, hG.2.2.2.1, hG.2.2.2.2.1, hG.2.2.2.2.2, hG.1, hG.2.1⟩⟩

/-! ### Monadicity of Negation Matrices and Non-Monadicity of Modified Gödel Matrix -/

/-- Unary negation `¬p` separates `valHalf` and `valZero` in the Łukasiewicz and Gödel matrices
(and their unary negation fragments), witnessing monadicity of all four matrices. -/
theorem lukasiewicz_and_godel_isMonadic :
    (logicMatrix .lukasiewicz).IsSeparator
        (mkUnaryTerm .neg (by decide) (Term.var ())) valHalf valZero ∧
      (logicMatrix .godel).IsSeparator
        (mkUnaryTerm .neg (by decide) (Term.var ())) valHalf valZero ∧
      (logicMatrix .lukasiewicz).IsMonadic ∧ (logicMatrix .lukNegFrag).IsMonadic ∧
      (logicMatrix .godel).IsMonadic ∧ (logicMatrix .godelNegFrag).IsMonadic := by
  have hU : ({valOne, valHalf, valZero} : Set (Fin 3)) = Set.univ := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    fin_cases x <;> decide
  have hmk {tag} (hD : logicDesignated tag = desOne) (hs : hasUnarySym tag .neg = true)
      (hz : evalUnarySym tag .neg valZero = valOne)
      (hh : evalUnarySym tag .neg valHalf ≠ valOne) :
      (logicMatrix tag).IsSeparator (mkUnaryTerm .neg hs (Term.var ())) valHalf valZero ∧
        (logicMatrix tag).IsMonadic :=
    let ⟨hD', hz', hh'⟩ := neg_desOne_eval hD hs hz hh
    ⟨Or.inr ⟨hz', hh'⟩, ((isMonadic_iff_exists_separator hD' hU).2).mpr ⟨_, Or.inr ⟨hz', hh'⟩⟩⟩
  have hLuk := hmk logicDesignated_lukasiewicz (by decide) rfl (by decide)
  have hGod := hmk logicDesignated_godel (by decide) rfl (by decide)
  exact ⟨hLuk.1, hGod.1, hLuk.2, (hmk logicDesignated_lukNegFrag (by decide) rfl (by decide)).2,
    hGod.2, (hmk logicDesignated_godelNegFrag (by decide) rfl (by decide)).2⟩

/-- Every unary formula over the Gödel signature takes values in `desTwo` on `valHalf` iff on
`valOne`. -/
theorem godelDesTwo_realize_mem_desTwo_iff (θ : (logicLanguage .godelDesTwo).Term Unit) :
    θ.realize (fun _ ↦ valHalf) ∈ desTwo ↔ θ.realize (fun _ ↦ valOne) ∈ desTwo := by
  have hneg : ∀ x, godelNeg x ∈ desTwo ↔ x ∉ desTwo := by simp only [mem_desTwo_iff]; decide
  have hconj : ∀ x y, lukConj x y ∈ desTwo ↔ x ∈ desTwo ∧ y ∈ desTwo := by
    simp only [mem_desTwo_iff]; decide
  have hdisj : ∀ x y, lukDisj x y ∈ desTwo ↔ x ∈ desTwo ∨ y ∈ desTwo := by
    simp only [mem_desTwo_iff]; decide
  have himp : ∀ x y, godelImp x y ∈ desTwo ↔ (x ∈ desTwo → y ∈ desTwo) := by
    simp only [mem_desTwo_iff]; decide
  induction θ with
  | var _ => simp only [Term.realize_var, mem_desTwo_iff, true_or, or_true]
  | @func n f ts ih =>
    match n with
    | 0 | _ + 3 => nomatch f
    | 1 => rw [realize_func_unary, realize_func_unary]; rcases f with ⟨s, hs⟩; cases s with
      | neg => exact (hneg _).trans <| (ih 0).not.trans (hneg _).symm
      | diam => cases hs
    | 2 => rw [realize_func_binary, realize_func_binary]; rcases f with ⟨s, hs⟩; cases s with
      | conj => exact (hconj _ _).trans <| ((ih 0).and (ih 1)).trans (hconj _ _).symm
      | disj => exact (hdisj _ _).trans <| ((ih 0).or (ih 1)).trans (hdisj _ _).symm
      | imp => exact (himp _ _).trans <| (imp_congr (ih 0) (ih 1)).trans (himp _ _).symm
      | bullet => cases hs

/-- Replacing `desOne` by `desTwo` in the Gödel matrix yields a non-monadic matrix. -/
theorem godelDesTwo_not_isMonadic : ¬ (logicMatrix .godelDesTwo).IsMonadic := fun hmon ↦
  let ⟨θ, hsep⟩ := (LogicalMatrix.isMonadic_iff _).mp hmon
    (by decide : (valHalf : Fin 3) ≠ valOne)
  ((LogicalMatrix.isSeparator_iff_not_iff ..).mp hsep) <| by
    simpa [logicDesignated_godelDesTwo] using godelDesTwo_realize_mem_desTwo_iff θ

/-! ### Algorithmic Calculus for Monadic Three-Valued Matrices, Soundness, and Completeness -/

section CalculusDefs
variable {L : Language.{u, v}} {A : Type*} [L.Structure A] [Nonempty A]

/-- Antecedent argument formulas $\bigcup_{i} \Omega_{x_i}(p_i)$ for an operation rule. -/
@[expose] def monadicArgPremises {P : Type*} (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (vars : ℕ ↪ P) {k : ℕ} (x : Fin k → A) : Set (L.Term P) :=
  ⋃ i : Fin k, (·.applyUnary (Term.var (vars i.1))) '' desSeps M d sep (x i)

/-- Succedent argument formulas $\bigcup_{i} \mho_{x_i}(p_i)$ for an operation rule. -/
@[expose] def monadicArgConclusions {P : Type*} (M : LogicalMatrix L A) (d : A)
    (sep : L.Term Unit) (vars : ℕ ↪ P) {k : ℕ} (x : Fin k → A) : Set (L.Term P) :=
  ⋃ i : Fin k, (·.applyUnary (Term.var (vars i.1))) '' ndesSeps M d sep (x i)

/-- Positive operation rule schema $\mathsf{r}_{c, x_1, \dots, x_k, T_y}$. -/
@[expose] def monadicRulePos {P : Type*} (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (vars : ℕ ↪ P) {k : ℕ} (c : L.Functions k) (x : Fin k → A) (Ty : L.Term Unit) :
    SetSetRule L P :=
  ⟨monadicArgPremises M d sep vars x, insert (Ty.applyUnary (Term.func c fun i ↦
    Term.var (vars i.1))) (monadicArgConclusions M d sep vars x)⟩

/-- Negative operation rule schema $\mathsf{r}_{c, x_1, \dots, x_k, F_y}$. -/
@[expose] def monadicRuleNeg {P : Type*} (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (vars : ℕ ↪ P) {k : ℕ} (c : L.Functions k) (x : Fin k → A) (Fy : L.Term Unit) :
    SetSetRule L P :=
  ⟨insert (Fy.applyUnary (Term.func c fun i : Fin k ↦ Term.var (vars i.1)))
    (monadicArgPremises M d sep vars x), monadicArgConclusions M d sep vars x⟩

/-- Definitional unfolding of `monadicArgPremises`. -/
theorem monadicArgPremises_def {P : Type*} (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (vars : ℕ ↪ P) {k : ℕ} (x : Fin k → A) :
    monadicArgPremises M d sep vars x =
      ⋃ i : Fin k, (·.applyUnary (Term.var (vars i.1))) '' desSeps M d sep (x i) := rfl

/-- Definitional unfolding of `monadicArgConclusions`. -/
theorem monadicArgConclusions_def {P : Type*} (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (vars : ℕ ↪ P) {k : ℕ} (x : Fin k → A) :
    monadicArgConclusions M d sep vars x =
      ⋃ i : Fin k, (·.applyUnary (Term.var (vars i.1))) '' ndesSeps M d sep (x i) := rfl

/-- Definitional unfolding of `monadicRulePos`. -/
theorem monadicRulePos_def {P : Type*} (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (vars : ℕ ↪ P) {k : ℕ} (c : L.Functions k) (x : Fin k → A) (Ty : L.Term Unit) :
    monadicRulePos M d sep vars c x Ty =
      ⟨monadicArgPremises M d sep vars x, insert (Ty.applyUnary (Term.func c fun i ↦
        Term.var (vars i.1))) (monadicArgConclusions M d sep vars x)⟩ := rfl

/-- Definitional unfolding of `monadicRuleNeg`. -/
theorem monadicRuleNeg_def {P : Type*} (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (vars : ℕ ↪ P) {k : ℕ} (c : L.Functions k) (x : Fin k → A) (Fy : L.Term Unit) :
    monadicRuleNeg M d sep vars c x Fy =
      ⟨insert (Fy.applyUnary (Term.func c fun i : Fin k ↦ Term.var (vars i.1)))
        (monadicArgPremises M d sep vars x), monadicArgConclusions M d sep vars x⟩ := rfl

/-- $\textsc{Set-Set}$ calculus $\mathsf{R}_{\mathbb{M}}$ associated to a three-valued monadic
matrix `M`, designated value `d`, and separator `sep` over an infinite variable set `P`. -/
noncomputable def monadicThreeValCalculus (M : LogicalMatrix L A) (d : A) (sep : L.Term Unit)
    (P : Type*) [Infinite P] : SetSetCalculus L P :=
  ⟨{r | ∃ (kc : Σ k : ℕ, L.Functions k) (x : Fin kc.1 → A) (Ty : L.Term Unit),
      Ty ∈ desSeps M d sep (Structure.funMap kc.2 x) ∧
        r = monadicRulePos M d sep (Infinite.natEmbedding P) kc.2 x Ty} ∪
    {r | ∃ (kc : Σ k : ℕ, L.Functions k) (x : Fin kc.1 → A) (Fy : L.Term Unit),
      Fy ∈ ndesSeps M d sep (Structure.funMap kc.2 x) ∧
        r = monadicRuleNeg M d sep (Infinite.natEmbedding P) kc.2 x Fy}⟩

/-- Schema membership characterization for `monadicThreeValCalculus`. -/
@[simp, grind =] theorem mem_monadicThreeValCalculus_schemas_iff (M : LogicalMatrix L A) (d : A)
    (sep : L.Term Unit) {P : Type*} [Infinite P] {r : SetSetRule L P} :
    r ∈ (monadicThreeValCalculus M d sep P).schemas ↔
      (∃ (kc : Σ k : ℕ, L.Functions k) (x : Fin kc.1 → A) (Ty : L.Term Unit),
        Ty ∈ desSeps M d sep (Structure.funMap kc.2 x) ∧
          r = monadicRulePos M d sep (Infinite.natEmbedding P) kc.2 x Ty) ∨
      (∃ (kc : Σ k : ℕ, L.Functions k) (x : Fin kc.1 → A) (Fy : L.Term Unit),
        Fy ∈ ndesSeps M d sep (Structure.funMap kc.2 x) ∧
          r = monadicRuleNeg M d sep (Infinite.natEmbedding P) kc.2 x Fy) := by rfl
end CalculusDefs

section MonadicThreeValSoundComplete
variable {L : Language.{u, v}} [L.Structure (Fin 3)] {M : LogicalMatrix L (Fin 3)}
  {d u₁ u₂ : Fin 3} {sep : L.Term Unit}

/-- Soundness of `monadicThreeValCalculus M d sep P` with respect to `M`. -/
theorem monadicThreeValCalculus_soundForMatrix (hD : M.designated = {d})
    (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ) (hsep : M.IsSeparator sep u₁ u₂)
    (P : Type*) [Infinite P] :
    (monadicThreeValCalculus M d sep P).SoundForMatrix M ∧ ∀ ⦃Γ Δ : Set (L.Term P)⦄,
      SetSetProvable (monadicThreeValCalculus M d sep P) Γ Δ → M.setSetRel P Γ Δ := by
  obtain ⟨_, _, _, _, hcompl⟩ := fin3_triple_univ hU; let vars := Infinite.natEmbedding P
  have harg {k : ℕ} {x : Fin k → Fin 3} {v : P → Fin 3}
      (hpre : ∀ γ ∈ monadicArgPremises M d sep vars x, γ.realize v ∈ M.designated)
      (hconc : ∀ δ ∈ monadicArgConclusions M d sep vars x, δ.realize v ∉ M.designated) (i) :
      v (vars i.1) = x i := by
    simpa only [Term.realize_var] using
      (realize_eq_iff_desSeps_ndesSeps hD hU hsep v (x i) (Term.var (vars i.1))).mpr
        ⟨fun θ hθ ↦ Set.mem_singleton_iff.mp (hD ▸ hpre _ (Set.mem_iUnion.mpr ⟨i, θ, hθ, rfl⟩)),
         fun θ hθ ↦ (hcompl _).mp fun heq ↦
          hconc _ (Set.mem_iUnion.mpr ⟨i, θ, hθ, rfl⟩) (hD ▸ Set.mem_singleton_iff.mpr heq)⟩
  have hhd {k} (c : L.Functions k) {x : Fin k → Fin 3} {v : P → Fin 3}
      (hvi : ∀ i : Fin k, v (vars i.1) = x i) :
      (Term.func c fun i : Fin k ↦ Term.var (Infinite.natEmbedding P i.1)).realize v =
        Structure.funMap c x := by simp [hvi, vars]
  have hsound : (monadicThreeValCalculus M d sep P).SoundForMatrix M := by
    intro r hr; rcases (mem_monadicThreeValCalculus_schemas_iff M d sep).mp hr with
      ⟨⟨k, c⟩, x, Ty, hTy, rfl⟩ | ⟨⟨k, c⟩, x, Fy, hFy, rfl⟩ <;>
      (rw [LogicalMatrix.setSetRel_iff]; intro v hv; by_contra hnot; push Not at hnot)
    · have hvi := harg hv fun δ hδ ↦ hnot δ (Set.mem_insert_of_mem _ hδ)
      exact hnot _ (Set.mem_insert _ _) (hD ▸ Set.mem_singleton_iff.mpr
        (((realize_eq_iff_desSeps_ndesSeps hD hU hsep v _ _).mp (hhd c hvi)).1 Ty hTy))
    · have hvi := harg (fun γ hγ ↦ hv γ (Set.mem_insert_of_mem _ hγ)) hnot
      exact (hcompl _).mpr
        (((realize_eq_iff_desSeps_ndesSeps hD hU hsep v _ _).mp (hhd c hvi)).2 Fy hFy)
        (Set.mem_singleton_iff.mp (hD ▸ hv _ (Set.mem_insert _ _)))
  exact ⟨hsound, fun _ _ hd ↦ SetSetCalculus.sound hsound hd⟩

/-- Bounded completeness helper: if `(Z ∩ S, Zᶜ ∩ S)` is not `S`-derivable for
`S := Term.sepSubtermClosure {Term.var (), sep} Ω`, a valuation agrees with `Z` on `subf(Ω)`. -/
theorem monadicThreeValCalculus_comphelper_bounded (hD : M.designated = {d})
    (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ) (hsep : M.IsSeparator sep u₁ u₂)
    {P : Type*} [Infinite P] {Ω Z : Set (L.Term P)}
    (hnot : ¬ SetSetProvableIn (monadicThreeValCalculus M d sep P)
      (Term.sepSubtermClosure {Term.var (), sep} Ω)
      (Z ∩ Term.sepSubtermClosure {Term.var (), sep} Ω)
      (Zᶜ ∩ Term.sepSubtermClosure {Term.var (), sep} Ω)) :
    ∃ v : P → Fin 3, ∀ φ ∈ Term.setSubtermClosure Ω,
      (φ.realize v = d ↔ φ ∈ Z) ∧ (φ ∉ Z → φ.realize v ∈ ({u₁, u₂} : Set (Fin 3))) := by
  classical
  obtain ⟨hdu₁, hdu₂, _, hmem, hcompl⟩ := fin3_triple_univ hU
  let S := Term.sepSubtermClosure ({Term.var (), sep} : Set _) Ω
  let vars := Infinite.natEmbedding P
  have happly_S {ψ θ} (hψ : ψ ∈ Term.setSubtermClosure Ω)
      (hθ : θ ∈ ({Term.var (), sep} : Set (L.Term Unit))) : θ.applyUnary ψ ∈ S :=
    (Set.mem_insert_iff.mp hθ).elim
      (fun h ↦ h ▸ (Term.applyUnary_var _).symm ▸
        Term.setSubtermClosure_subset_sepSubtermClosure _ Ω hψ) fun h ↦
      (Set.mem_singleton_iff.mp h) ▸
        Or.inr ⟨sep, Set.mem_insert_of_mem _ (Set.mem_singleton _), _, hψ, rfl⟩
  obtain ⟨a, b, had, hbd, hsa, hsb, hcases⟩ : ∃ a b : Fin 3, a ≠ d ∧ b ≠ d ∧
      sep.realize (fun _ ↦ a) ∈ M.designated ∧ sep.realize (fun _ ↦ b) ∉ M.designated ∧
      ∀ z : Fin 3, z = d ∨ z = a ∨ z = b :=
    hsep.elim (fun h ↦ ⟨u₁, u₂, hdu₁.symm, hdu₂.symm, h.1, h.2, hmem⟩)
      fun h ↦ ⟨u₂, u₁, hdu₂.symm, hdu₁.symm, h.1, h.2, fun z ↦ (hmem z).imp_right Or.symm⟩
  obtain ⟨hOd, hUd, hOa, hUa, hOb, hUb⟩ := seps_config_left hD had hbd hsa hsb
  let cz (φ : L.Term P) (x : Fin 3) : Prop :=
    (∀ θ ∈ desSeps M d sep x, θ.applyUnary φ ∈ Z) ∧ ∀ θ ∈ ndesSeps M d sep x, θ.applyUnary φ ∉ Z
  have hcd (φ) : cz φ d ↔ φ ∈ Z := by dsimp only [cz]; rw [hOd, hUd]; simp
  have hca (φ) : cz φ a ↔ sep.applyUnary φ ∈ Z ∧ φ ∉ Z := by dsimp only [cz]; rw [hOa, hUa]; simp
  have hcb (φ) : cz φ b ↔ φ ∉ Z ∧ sep.applyUnary φ ∉ Z := by dsimp only [cz]; rw [hOb, hUb]; simp
  have huniq (φ) {y x} (hy : cz φ y) (hx : cz φ x) : y = x := by
    rcases hcases y with hy' | hy' | hy' <;> rcases hcases x with hx' | hx' | hx' <;>
      (rw [hy'] at hy ⊢; rw [hx'] at hx ⊢) <;> simp only [hcd, hca, hcb] at hy hx <;> tauto
  let v (p : P) := if Term.var p ∈ Z then d else if sep.applyUnary (Term.var p) ∈ Z then a else b
  have hP : ∀ φ ∈ Term.setSubtermClosure Ω, ∀ x : Fin 3, φ.realize v = x ↔ cz φ x := by
    intro φ; induction φ with
    | var p =>
      intro _ x; have hv_ok : cz (Term.var p) (v p) := by
        dsimp only [v]; split_ifs with hp hs
        exacts [(hcd _).mpr hp, (hca _).mpr ⟨hs, hp⟩, (hcb _).mpr ⟨hp, hs⟩]
      simp only [Term.realize_var]; exact ⟨fun heq ↦ heq ▸ hv_ok, huniq (Term.var p) hv_ok⟩
    | @func k c ts ih =>
      intro hφ x
      have hts (i) : ts i ∈ Term.setSubtermClosure Ω := Term.isSubterm_mem_setSubtermClosure
        ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) hφ
      let xi : Fin k → Fin 3 := fun i ↦ (ts i).realize v; let y := Structure.funMap c xi
      have hxi (i) : cz (ts i) (xi i) := (ih i (hts i) (xi i)).mp rfl
      let σ (p) := if h : ∃ i : Fin k, vars i.1 = p then ts (Classical.choose h) else Term.var p
      have hσ (i) : σ (vars i.1) = ts i := by
        have hex : ∃ j : Fin k, vars j.1 = vars i.1 := ⟨i, rfl⟩
        have hp : σ (vars i.1) = ts (Classical.choose hex) := by dsimp only [σ]; split_ifs; rfl
        rw [hp, Fin.ext (vars.injective (Classical.choose_spec hex))]
      have hhd : (Term.func c fun i : Fin k ↦ Term.var (vars i.1)).subst σ = Term.func c ts :=
        by simp only [Term.subst, hσ]
      have hPre : ∀ γ ∈ monadicArgPremises M d sep vars xi, γ.subst σ ∈ Z ∩ S := by
        rintro _ ⟨_, ⟨i, rfl⟩, θ, hθ, rfl⟩; rw [Term.subst_applyUnary]; simp only [Term.subst, hσ]
        exact ⟨(hxi i).1 θ hθ, happly_S (hts i) (desSeps_subset M d sep (xi i) hθ)⟩
      have hConc : ∀ δ ∈ monadicArgConclusions M d sep vars xi, δ.subst σ ∈ Zᶜ ∩ S := by
        rintro _ ⟨_, ⟨i, rfl⟩, θ, hθ, rfl⟩; rw [Term.subst_applyUnary]; simp only [Term.subst, hσ]
        exact ⟨(hxi i).2 θ hθ, happly_S (hts i) (ndesSeps_subset M d sep (xi i) hθ)⟩
      have hy_ok : cz (Term.func c ts) y := ⟨fun Ty hTy ↦ by
        by_contra hTyZ; refine hnot (setSetProvableIn_step
          ((mem_monadicThreeValCalculus_schemas_iff M d sep).mpr (Or.inl ⟨⟨k, c⟩, xi, Ty, hTy,
            rfl⟩)) σ hPre ?_ ?_)
        · rintro δ (rfl | hδ); · rw [Term.subst_applyUnary, hhd]
                                 exact happly_S hφ (desSeps_subset M d sep y hTy)
          exact (hConc δ hδ).2
        · rintro δ (rfl | hδ)
          · rw [Term.subst_applyUnary, hhd]; exact SetSetProvableIn.overlap
              ⟨_, Set.mem_insert _ _, ⟨hTyZ, happly_S hφ (desSeps_subset M d sep y hTy)⟩⟩
          · exact SetSetProvableIn.overlap ⟨_, Set.mem_insert _ _, hConc δ hδ⟩,
        fun Fy hFy hFyZ ↦ hnot <| setSetProvableIn_step
          ((mem_monadicThreeValCalculus_schemas_iff M d sep).mpr (Or.inr ⟨⟨k, c⟩, xi, Fy, hFy,
            rfl⟩)) σ
          (by rintro γ (rfl | hγ); · rw [Term.subst_applyUnary, hhd]
                                     exact ⟨hFyZ, happly_S hφ (ndesSeps_subset M d sep y hFy)⟩
              exact hPre γ hγ)
          (fun δ hδ ↦ (hConc δ hδ).2)
          fun δ hδ ↦ SetSetProvableIn.overlap ⟨_, Set.mem_insert _ _, hConc δ hδ⟩⟩
      exact ⟨fun heq ↦ heq ▸ hy_ok, huniq (Term.func c ts) hy_ok⟩
  exact ⟨v, fun φ hφ ↦ ⟨(hP φ hφ d).trans (hcd φ),
    fun hnZ ↦ (hcompl _).mp fun hd ↦ hnZ (((hP φ hφ d).trans (hcd φ)).mp hd)⟩⟩

/-- Completeness helper lemma: if `(Z, Zᶜ)` has no `{p, sep}`-analytic proof in
`monadicThreeValCalculus M d sep P`, some valuation maps `Z` to `{d}` and `Zᶜ` into `{u₁, u₂}`. -/
theorem monadicThreeValCalculus_comphelper (hD : M.designated = {d})
    (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ) (hsep : M.IsSeparator sep u₁ u₂)
    {P : Type*} [Infinite P] {Z : Set (L.Term P)}
    (hnot : ¬ SetSetProvableIn (monadicThreeValCalculus M d sep P)
      (Term.sepSubtermClosure {Term.var (), sep} (Z ∪ Zᶜ)) Z Zᶜ) :
    ∃ v : P → Fin 3,
      (∀ φ ∈ Z, φ.realize v = d) ∧ (∀ φ ∈ Zᶜ, φ.realize v ∈ ({u₁, u₂} : Set (Fin 3))) := by
  have huniv : Term.sepSubtermClosure ({Term.var (), sep} : Set (L.Term Unit))
      (Set.univ : Set (L.Term P)) = Set.univ := Set.Subset.antisymm (Set.subset_univ _)
    fun φ _ ↦ Or.inl (Term.subset_setSubtermClosure Set.univ (Set.mem_univ φ))
  obtain ⟨v, hv⟩ := monadicThreeValCalculus_comphelper_bounded hD hU hsep (Ω := Set.univ) (Z := Z)
    (by rw [huniv, Set.inter_univ, Set.inter_univ]; rwa [Set.union_compl_self, huniv] at hnot)
  exact ⟨v, fun φ hφ ↦ (hv φ (Term.subset_setSubtermClosure _ (Set.mem_univ φ))).1.mpr hφ,
    fun φ hφ ↦ (hv φ (Term.subset_setSubtermClosure _ (Set.mem_univ φ))).2 hφ⟩

/-- Over a finite signature `L`, `monadicThreeValCalculus M d sep P` is a finite, finitary,
adequate, and `{Term.var (), sep}`-analytic axiomatization of `M`. -/
theorem monadicThreeValCalculus_complete_analytic [Finite (Σ k : ℕ, L.Functions k)]
    (hD : M.designated = {d}) (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ)
    (hsep : M.IsSeparator sep u₁ u₂) (P : Type*) [Infinite P] :
    (monadicThreeValCalculus M d sep P).schemas.Finite ∧
      (monadicThreeValCalculus M d sep P).IsFinitary ∧
      (monadicThreeValCalculus M d sep P).AdequateForMatrix M ∧
      (monadicThreeValCalculus M d sep P).IsThetaAnalytic {Term.var (), sep} ∧
      ∀ ⦃Φ Ψ : Set (L.Term P)⦄, M.setSetRel P Φ Ψ →
        SetSetProvableIn (monadicThreeValCalculus M d sep P)
          (Term.sepSubtermClosure {Term.var (), sep} (Φ ∪ Ψ)) Φ Ψ := by
  classical
  obtain ⟨_, _, _, _, hcompl⟩ := fin3_triple_univ hU
  let R := monadicThreeValCalculus M d sep P; let vars := Infinite.natEmbedding P
  have hfinI {k} (s : Fin k → Set (L.Term Unit)) (hs : ∀ i, s i ⊆ {Term.var (), sep}) :
      (⋃ i, (·.applyUnary (Term.var (vars i.1))) '' s i).Finite :=
    Set.finite_iUnion fun i ↦ (((Set.finite_singleton sep).insert _).subset (hs i)).image _
  have hsound := (monadicThreeValCalculus_soundForMatrix hD hU hsep P).1
  have hprovIn : ∀ ⦃Φ Ψ : Set (L.Term P)⦄, M.setSetRel P Φ Ψ →
      SetSetProvableIn R (Term.sepSubtermClosure {Term.var (), sep} (Φ ∪ Ψ)) Φ Ψ :=
    fun {Φ Ψ} hM ↦ by
      obtain ⟨Φ₀, Ψ₀, hΦ₀, hΨ₀, hM₀⟩ := M.setSetRel_finitary hM
      let S₀ := Term.sepSubtermClosure ({Term.var (), sep} : Set _) ((Φ₀ : Set (L.Term P)) ∪ ↑Ψ₀)
      have hS₀ : S₀.Finite := Term.finite_sepSubtermClosure ((Set.finite_singleton sep).insert _)
        (Φ₀.finite_toSet.union Ψ₀.finite_toSet)
      suffices h₀ : SetSetProvableIn R S₀ ↑Φ₀ ↑Ψ₀ from h₀.weaken
        (Term.sepSubtermClosure_mono Set.Subset.rfl (Set.union_subset_union hΦ₀ hΨ₀)) hΦ₀ hΨ₀
      by_contra hnot
      have hpart (rem : Finset (L.Term P)) : ∀ T F, ¬ SetSetProvableIn R S₀ T F →
          ∃ T' F', T ⊆ T' ∧ F ⊆ F' ∧ (∀ χ ∈ rem, χ ∈ T' ∨ χ ∈ F') ∧
            ¬ SetSetProvableIn R S₀ T' F' := by
        induction rem using Finset.induction_on with
        | empty => exact fun T F hn ↦ ⟨T, F, Set.Subset.rfl, Set.Subset.rfl, by simp, hn⟩
        | @insert a rem' _ ih =>
          intro T F hn; by_cases hL : SetSetProvableIn R S₀ (insert a T) F
          · obtain ⟨T', F', hT, hF, hr, hn'⟩ := ih T (insert a F) fun hR ↦ hn (hL.cut hR)
            exact ⟨T', F', hT, (Set.subset_insert a F).trans hF, fun χ hχ ↦ (Finset.mem_insert.mp
              hχ).elim (fun h ↦ Or.inr (hF (h ▸ Set.mem_insert a F))) (hr χ), hn'⟩
          · obtain ⟨T', F', hT, hF, hr, hn'⟩ := ih (insert a T) F hL
            exact ⟨T', F', (Set.subset_insert a T).trans hT, hF, fun χ hχ ↦ (Finset.mem_insert.mp
              hχ).elim (fun h ↦ Or.inl (hT (h ▸ Set.mem_insert a T))) (hr χ), hn'⟩
      obtain ⟨T, F, hΦT, hΨF, hall, hnotTF⟩ := hpart hS₀.toFinset ↑Φ₀ ↑Ψ₀ hnot
      obtain ⟨v, hv⟩ := monadicThreeValCalculus_comphelper_bounded hD hU hsep (Ω := ↑Φ₀ ∪ ↑Ψ₀)
        (Z := T) fun hd ↦ hnotTF (hd.weaken Set.Subset.rfl Set.inter_subset_left
          fun χ ⟨hnT, hχS⟩ ↦ (hall χ (hS₀.mem_toFinset.mpr hχS)).resolve_left hnT)
      obtain ⟨ψ, hψΨ, hψD⟩ := (LogicalMatrix.setSetRel_iff ..).mp hM₀ v fun φ hφΦ ↦
        hD ▸ Set.mem_singleton_iff.mpr
          ((hv φ (Term.subset_setSubtermClosure _ (Or.inl hφΦ))).1.mpr (hΦT hφΦ))
      exact (hcompl _).mpr ((hv ψ (Term.subset_setSubtermClosure _ (Or.inr hψΨ))).2
        fun hψT ↦ hnotTF (SetSetProvableIn.overlap ⟨ψ, hψT, hΨF hψΨ⟩))
        (Set.mem_singleton_iff.mp (hD ▸ hψD))
  let enum : (Σ kc : (Σ k, L.Functions k), (Fin kc.1 → Fin 3) × Bool × Bool) → SetSetRule L P :=
    fun ⟨kc, x, pos, isSep⟩ ↦ let θ := if isSep then sep else Term.var ()
      if pos then monadicRulePos M d sep vars kc.2 x θ else monadicRuleNeg M d sep vars kc.2 x θ
  refine ⟨(Set.finite_range enum).subset fun r hr ↦ ?_, fun r hr ↦ ?_,
    (SetSetCalculus.adequateForMatrix_iff_sound_and_complete ..).mpr ⟨hsound,
      fun _ _ hM ↦ (hprovIn hM).weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩,
    (SetSetCalculus.isThetaAnalytic_iff ..).mpr fun _ _ hp ↦
      hprovIn (SetSetCalculus.sound hsound hp), hprovIn⟩
  · rcases (mem_monadicThreeValCalculus_schemas_iff M d sep).mp hr with
      ⟨kc, x, Ty, hTy, rfl⟩ | ⟨kc, x, Fy, hFy, rfl⟩
    · rcases Set.mem_insert_iff.mp (desSeps_subset M d sep _ hTy) with rfl | h
      · exact ⟨⟨kc, x, true, false⟩, rfl⟩
      · rw [Set.mem_singleton_iff.mp h]; exact ⟨⟨kc, x, true, true⟩, rfl⟩
    · rcases Set.mem_insert_iff.mp (ndesSeps_subset M d sep _ hFy) with rfl | h
      · exact ⟨⟨kc, x, false, false⟩, rfl⟩
      · rw [Set.mem_singleton_iff.mp h]; exact ⟨⟨kc, x, false, true⟩, rfl⟩
  · rcases (mem_monadicThreeValCalculus_schemas_iff M d sep).mp hr with
      ⟨⟨k, c⟩, x, _, _, rfl⟩ | ⟨⟨k, c⟩, x, _, _, rfl⟩
    · exact ⟨hfinI _ fun i ↦ desSeps_subset M d sep (x i),
        (hfinI _ fun i ↦ ndesSeps_subset M d sep (x i)).insert _⟩
    · exact ⟨(hfinI _ fun i ↦ desSeps_subset M d sep (x i)).insert _,
        hfinI _ fun i ↦ ndesSeps_subset M d sep (x i)⟩
end MonadicThreeValSoundComplete

/-! ### Streamlining Subprocedures `(S1)`–`(S5')` and Two-Designated-Values Extension -/

section Streamlining
variable {L : Language.{u, v}} {P : Type w} {A : Type*} [L.Structure A] [Nonempty A]
  {R : SetSetCalculus L P} {M : LogicalMatrix L A} {Θ : Set (L.Term Unit)}

/-- Subcalculus removing all rule schemas whose antecedent and succedent overlap. -/
@[expose] def removeOverlap (R : SetSetCalculus L P) : SetSetCalculus L P :=
  ⟨{r ∈ R.schemas | r.premises ∩ r.conclusions = ∅}⟩

private theorem adequate_and_analytic_of_provable_eq {R' : SetSetCalculus L P}
    (hprov : SetSetProvable R' = SetSetProvable R)
    (hbd : ∀ Γ Δ, SetSetProvableIn R (Term.sepSubtermClosure Θ (Γ ∪ Δ)) Γ Δ →
      SetSetProvableIn R' (Term.sepSubtermClosure Θ (Γ ∪ Δ)) Γ Δ) :
    (R.AdequateForMatrix M → R'.AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → R'.IsThetaAnalytic Θ) := by
  refine ⟨?_, ?_⟩
  · rw [SetSetCalculus.adequateForMatrix_def, SetSetCalculus.adequateForMatrix_def, hprov]
    exact id
  · rw [SetSetCalculus.isThetaAnalytic_iff, SetSetCalculus.isThetaAnalytic_iff]
    intro hana Γ Δ hd; rw [hprov] at hd; exact hbd Γ Δ (hana Γ Δ hd)

/-- Streamlining `(S1)`: removing overlapping schemas preserves bounded derivability,
finitariness, matrix adequacy, and $\Theta$-analyticity. -/
theorem streamlineS1_removeOverlap :
    (∀ S, SetSetProvableIn (removeOverlap R) S = SetSetProvableIn R S) ∧
      (R.IsFinitary → (removeOverlap R).IsFinitary) ∧
      (R.AdequateForMatrix M → (removeOverlap R).AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → (removeOverlap R).IsThetaAnalytic Θ) := by
  have hbd (S) : SetSetProvableIn (removeOverlap R) S = SetSetProvableIn R S := by
    ext Γ Δ; refine ⟨fun ⟨d⟩ ↦ ⟨d.monoCalculus (Set.sep_subset _ _)⟩, ?_⟩
    rintro ⟨d⟩; induction d with
    | overlap h => exact SetSetProvableIn.overlap h
    | @step Γ' Δ' r σ hr hpre hS _ ih =>
      by_cases hr' : r ∈ (removeOverlap R).schemas
      · exact setSetProvableIn_step hr' σ hpre hS ih
      · obtain ⟨χ, hχp, hχc⟩ := Set.nonempty_iff_ne_empty.mpr fun he ↦ hr' ⟨hr, he⟩
        exact (ih χ hχc).weaken Set.Subset.rfl (Set.insert_subset (hpre χ hχp) Set.Subset.rfl)
          Set.Subset.rfl
  have haa := adequate_and_analytic_of_provable_eq (M := M) (Θ := Θ) (hbd Set.univ)
    fun _ _ h ↦ hbd _ ▸ h
  exact ⟨hbd, fun hfin r hr ↦ hfin r hr.1, haa.1, haa.2⟩

private theorem setSetProvableIn_le_of_exists_subrule {R' : SetSetCalculus L P}
    (hsub : ∀ r ∈ R.schemas, ∃ r' ∈ R'.schemas, IsSubrule r' r)
    {S Γ Δ : Set (L.Term P)} (hd : SetSetProvableIn R S Γ Δ) : SetSetProvableIn R' S Γ Δ := by
  obtain ⟨d⟩ := hd; induction d with
  | overlap h => exact SetSetProvableIn.overlap h
  | @step Γ' Δ' r σ hr hpre hS _ ih =>
    obtain ⟨r', hr', hs⟩ := hsub r hr
    exact setSetProvableIn_step hr' σ (fun γ hγ ↦ hpre γ (hs.1 hγ))
      (fun δ hδ ↦ hS δ (hs.2 hδ)) fun δ hδ ↦ ih δ (hs.2 hδ)

private theorem streamline_of_subrule_and_derivable {R' : SetSetCalculus L P}
    (hsub : ∀ r ∈ R.schemas, ∃ r' ∈ R'.schemas, IsSubrule r' r)
    (hder : ∀ r' ∈ R'.schemas, SetSetProvable R r'.premises r'.conclusions) :
    SetSetProvable R' = SetSetProvable R ∧ (R.AdequateForMatrix M → R'.AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → R'.IsThetaAnalytic Θ) :=
  let hprov := setSetProvable_eq_of_mutual_derivable hder fun _ hr ↦
    setSetProvableIn_le_of_exists_subrule hsub (SetSetProvable.rule_base hr)
  let haa := adequate_and_analytic_of_provable_eq (M := M) (Θ := Θ) hprov
    fun _ _ ↦ setSetProvableIn_le_of_exists_subrule hsub
  ⟨hprov, haa.1, haa.2⟩

/-- Streamlining `(S2)`: erasing a schema `r₀` diluted from another schema in `R.erase r₀`
preserves bounded derivability, matrix adequacy, and $\Theta$-analyticity. -/
theorem streamlineS2_removeDilution {r₀ : SetSetRule L P}
    (hdil : ∃ r' ∈ (R.erase r₀).schemas, IsDilution r₀ r') :
    (∀ S, SetSetProvableIn (R.erase r₀) S = SetSetProvableIn R S) ∧
      (R.AdequateForMatrix M → (R.erase r₀).AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → (R.erase r₀).IsThetaAnalytic Θ) := by
  classical
  have hsub : (R.erase r₀).schemas ⊆ R.schemas :=
    (SetSetCalculus.schemas_erase R r₀).symm ▸ Set.sdiff_subset
  have hex : ∀ r ∈ R.schemas, ∃ r' ∈ (R.erase r₀).schemas, IsSubrule r' r := fun r hr ↦
    if heq : r = r₀ then heq ▸ hdil
    else ⟨r, (SetSetCalculus.schemas_erase R r₀).symm ▸ ⟨hr, heq⟩, Set.Subset.rfl, Set.Subset.rfl⟩
  have h := streamline_of_subrule_and_derivable (M := M) (Θ := Θ) hex
    fun _ hr ↦ SetSetProvable.rule_base (hsub hr)
  exact ⟨fun _ ↦ by ext; exact ⟨fun ⟨d⟩ ↦ ⟨d.monoCalculus hsub⟩,
    setSetProvableIn_le_of_exists_subrule hex⟩, h.2.1, h.2.2⟩

/-- Streamlining `(S3)`: replacing a cut-pair `⟨insert φ Φ, Ψ⟩` and `⟨Φ, insert φ Ψ⟩` by
`⟨Φ, Ψ⟩` preserves `SetSetProvable`, matrix adequacy, and $\Theta$-analyticity. -/
theorem streamlineS3_replaceCutPair {Φ Ψ : Set (L.Term P)} {φ : L.Term P}
    (hr₁ : (⟨insert φ Φ, Ψ⟩ : SetSetRule L P) ∈ R.schemas)
    (hr₂ : (⟨Φ, insert φ Ψ⟩ : SetSetRule L P) ∈ R.schemas) :
    let R' := R.replacePair ⟨insert φ Φ, Ψ⟩ ⟨Φ, insert φ Ψ⟩ ⟨Φ, Ψ⟩
    SetSetProvable R' = SetSetProvable R ∧ (R.AdequateForMatrix M → R'.AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → R'.IsThetaAnalytic Θ) := by
  refine streamline_of_subrule_and_derivable (fun r hr ↦ ?_) fun r hr ↦ ?_
  · by_cases h1 : r = ⟨insert φ Φ, Ψ⟩
    · subst h1; exact ⟨⟨Φ, Ψ⟩, (SetSetCalculus.schemas_replacePair ..).symm ▸ Set.mem_insert _ _,
        Set.subset_insert φ Φ, Set.Subset.rfl⟩
    · by_cases h2 : r = ⟨Φ, insert φ Ψ⟩
      · subst h2
        exact ⟨⟨Φ, Ψ⟩, (SetSetCalculus.schemas_replacePair ..).symm ▸ Set.mem_insert _ _,
          Set.Subset.rfl, Set.subset_insert φ Ψ⟩
      · exact ⟨r, (SetSetCalculus.schemas_replacePair ..).symm ▸
          Set.mem_insert_of_mem _ ⟨hr, by simp [h1, h2]⟩, Set.Subset.rfl, Set.Subset.rfl⟩
  · rw [SetSetCalculus.schemas_replacePair] at hr; rcases hr with rfl | hr
    exacts [SetSetProvableIn.cut (SetSetProvable.rule_base hr₁) (SetSetProvable.rule_base hr₂),
      SetSetProvable.rule_base hr.1]

/-- Streamlining `(S4)`: replacing a schema `r₀` by a subrule `r'` derivable in `R` preserves
`SetSetProvable`, matrix adequacy, and $\Theta$-analyticity. -/
theorem streamlineS4_replaceSubrule {r₀ r' : SetSetRule L P} (hsub : IsSubrule r' r₀)
    (hder : SetSetProvable R r'.premises r'.conclusions) :
    SetSetProvable (R.replace r₀ r') = SetSetProvable R ∧
      (R.AdequateForMatrix M → (R.replace r₀ r').AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → (R.replace r₀ r').IsThetaAnalytic Θ) := by
  refine streamline_of_subrule_and_derivable (fun r hr ↦ ?_) fun r hr ↦ ?_
  · by_cases heq : r = r₀
    · subst heq; exact ⟨r', (SetSetCalculus.schemas_replace ..).symm ▸ Set.mem_insert _ _, hsub⟩
    · exact ⟨r, (SetSetCalculus.schemas_replace ..).symm ▸ Set.mem_insert_of_mem _ ⟨hr, heq⟩,
        Set.Subset.rfl, Set.Subset.rfl⟩
  · rw [SetSetCalculus.schemas_replace] at hr; rcases hr with rfl | hr
    exacts [hder, SetSetProvable.rule_base hr.1]

/-- Streamlining `(S5')` (repaired substitution quantifier): erasing `r₀` when an `RDerivTree`
proof `t` in `R.erase r₀` stays in `Term.sepSubtermClosure Θ Ω` under all `σ` mapping `r₀` there. -/
theorem streamlineS5_removeAnalyticDerivable {r₀ : SetSetRule L P} {Φ₀ : Set (L.Term P)}
    (hΦ₀ : Φ₀ ⊆ r₀.premises) (t : RDerivTree (R.erase r₀) Φ₀) (hcl : t.IsClosedFor r₀.conclusions)
    (hbound : ∀ (Ω : Set (L.Term P)) (σ : P → L.Term P),
      (r₀.subst σ).premises ⊆ Term.sepSubtermClosure Θ Ω →
      (r₀.subst σ).conclusions ⊆ Term.sepSubtermClosure Θ Ω →
      (fun χ ↦ χ.subst σ) '' t.fmlas ⊆ Term.sepSubtermClosure Θ Ω) :
    SetSetProvable (R.erase r₀) = SetSetProvable R ∧
      (R.AdequateForMatrix M → (R.erase r₀).AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → (R.erase r₀).IsThetaAnalytic Θ) := by
  classical
  have ht_in : SetSetProvableIn (R.erase r₀) t.fmlas Φ₀ r₀.conclusions :=
    (exists_rProof_fmlas_subset_iff_setSetProvableIn t.root_subset_fmlas).mp
      ⟨Φ₀, Set.Subset.rfl, t, hcl, Set.Subset.rfl⟩
  have hprov : SetSetProvable (R.erase r₀) = SetSetProvable R :=
    setSetProvable_eq_of_mutual_derivable
      (fun _ hr ↦ SetSetProvable.rule_base ((SetSetCalculus.schemas_erase R r₀ ▸ hr).1))
      fun r hr ↦ if heq : r = r₀ then heq ▸ ht_in.weaken (Set.subset_univ _) hΦ₀ Set.Subset.rfl
        else SetSetProvable.rule_base ((SetSetCalculus.schemas_erase R r₀).symm ▸ ⟨hr, heq⟩)
  have haa := adequate_and_analytic_of_provable_eq (M := M) (Θ := Θ) hprov fun Γ Δ ⟨d⟩ ↦ by
    let S := Term.sepSubtermClosure Θ (Γ ∪ Δ)
    have haux : ∀ {Γ' Δ'}, SetSetDerivIn R S Γ' Δ' → Γ' ⊆ S →
        SetSetProvableIn (R.erase r₀) S Γ' Δ' := by
      intro Γ' Δ' d'; induction d' with
      | overlap h => exact fun _ ↦ SetSetProvableIn.overlap h
      | @step Γ' Δ' r σ hr hpre hS _ ih =>
        intro hΓ'S; by_cases heq : r = r₀
        · subst heq; refine SetSetProvableIn.cut_set ((ht_in.subst σ).weaken
            (hbound (Γ ∪ Δ) σ (by rintro _ ⟨γ, hγ, rfl⟩; exact hΓ'S (hpre γ hγ))
              (by rintro _ ⟨δ, hδ, rfl⟩; exact hS δ hδ))
            (by rintro _ ⟨γ, hγ, rfl⟩; exact hpre γ (hΦ₀ hγ)) Set.Subset.rfl) ?_
          rintro _ ⟨δ, hδ, rfl⟩; exact ih δ hδ (Set.insert_subset (hS δ hδ) hΓ'S)
        · exact setSetProvableIn_step ((SetSetCalculus.schemas_erase R r₀).symm ▸ ⟨hr, heq⟩) σ
            hpre hS fun δ hδ ↦ ih δ hδ (Set.insert_subset (hS δ hδ) hΓ'S)
    exact haux d (Set.subset_union_left.trans ((Term.subset_setSubtermClosure (Γ ∪ Δ)).trans
      (Term.setSubtermClosure_subset_sepSubtermClosure Θ (Γ ∪ Δ))))
  exact ⟨hprov, haa.1, haa.2⟩

/-- Subformula-bounded specialization of `streamlineS5_removeAnalyticDerivable`. -/
theorem streamlineS5_of_subtermFmlas {r₀ : SetSetRule L P} {Φ₀ : Set (L.Term P)}
    (hΦ₀ : Φ₀ ⊆ r₀.premises) (t : RDerivTree (R.erase r₀) Φ₀) (hcl : t.IsClosedFor r₀.conclusions)
    (hΘ : ∀ θ ∈ Θ, ∀ s, s.IsSubterm θ → s ∈ Θ ∨ s = Term.var ())
    (hfmlas : t.fmlas ⊆ Term.setSubtermClosure (r₀.premises ∪ r₀.conclusions)) :
    SetSetProvable (R.erase r₀) = SetSetProvable R ∧
      (R.AdequateForMatrix M → (R.erase r₀).AdequateForMatrix M) ∧
      (R.IsThetaAnalytic Θ → (R.erase r₀).IsThetaAnalytic Θ) := by
  refine streamlineS5_removeAnalyticDerivable hΦ₀ t hcl fun Ω σ hpre hconc ↦ ?_
  rintro _ ⟨χ, hχt, rfl⟩; obtain ⟨ξ, hξ, hsub⟩ := Term.mem_setSubtermClosure_iff.mp (hfmlas hχt)
  exact Term.isSubterm_mem_sepSubtermClosure_of_subterms hΘ (hsub.subst σ)
    (hξ.elim (fun hp ↦ hpre ⟨ξ, hp, rfl⟩) fun hc ↦ hconc ⟨ξ, hc, rfl⟩)
end Streamlining

/-- Turning `monadicThreeValCalculus M₁.compl d sep P` upside down yields a finite, finitary,
adequate, `{Term.var (), sep}`-analytic calculus for a monadic matrix `M₁` with `D = {u₁, u₂}`. -/
theorem monadicTwoDesignated_upsideDown {L : Language.{u, v}} [L.Structure (Fin 3)]
    [Finite (Σ k : ℕ, L.Functions k)] {M₁ : LogicalMatrix L (Fin 3)} {d u₁ u₂ : Fin 3}
    {sep : L.Term Unit} (hD₁ : M₁.designated = {u₁, u₂})
    (hU : ({d, u₁, u₂} : Set (Fin 3)) = Set.univ) (hsep : M₁.compl.IsSeparator sep u₁ u₂)
    (P : Type*) [Infinite P] :
    (monadicThreeValCalculus M₁.compl d sep P).flip.schemas.Finite ∧
      (monadicThreeValCalculus M₁.compl d sep P).flip.IsFinitary ∧
      (monadicThreeValCalculus M₁.compl d sep P).flip.AdequateForMatrix M₁ ∧
      (monadicThreeValCalculus M₁.compl d sep P).flip.IsThetaAnalytic {Term.var (), sep} := by
  obtain ⟨_, _, _, _, hcompl⟩ := fin3_triple_univ hU
  have hD₂ : M₁.compl.designated = {d} := by
    ext z; simp only [LogicalMatrix.compl_designated, hD₁, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun hz ↦ Decidable.byContradiction fun hne ↦ hz ((hcompl z).mp hne),
      fun hzd hz ↦ (hcompl z).mpr hz hzd⟩
  obtain ⟨hfinS, hfinR, hadq, hana, _⟩ := monadicThreeValCalculus_complete_analytic hD₂ hU hsep P
  have hadq' := (SetSetCalculus.flip_adequateForMatrix_compl hfinR M₁.compl).mpr hadq
  rw [M₁.compl_compl] at hadq'
  exact ⟨(SetSetCalculus.finite_flip_schemas_iff _).mpr hfinS,
    (SetSetCalculus.flip_isFinitary_iff _).mpr hfinR, hadq',
    (SetSetCalculus.flip_isThetaAnalytic_iff hfinR _).mpr hana⟩

end Papers.arxiv_2401_03274
