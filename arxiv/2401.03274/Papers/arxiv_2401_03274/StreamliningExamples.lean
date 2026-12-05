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

public import Papers.arxiv_2401_03274.MonadicThreeValued
public import Papers.arxiv_2401_03274.MultipleConclusionExamples
public import Papers.arxiv_2401_03274.NonMonadicDisj

/-!
# Streamlined Monadic Set-Set Calculi and Analytic Completeness of Case-Study Systems

Formalizes Section 5.1 streamlined calculi (`MultipleConclusionCalculi.tex`, lines 1123–1401),
adequacy and $\{p, \neg p\}$-analyticity of `s3ImpNegCalculus`, `bkCalculus`, and `pwkCalculus`
(lines 55–209), and monadic axiomatizability of Pałasińska's $\mathbf{L_7}$ (`CaseStudies.tex`,
lines 1206–1223) in Greati et al. (`arXiv:2401.03274v1`), under standard Lean axioms.
-/

public section
universe u v w
namespace Papers.arxiv_2401_03274
open FirstOrder FirstOrder.Language MatrixLogic

section PartitionEngine
variable {L : Language.{u, v}} {P : Type w}
private abbrev Unprov (R : SetSetCalculus L P) (S T) := ¬ SetSetProvableIn R S T (S \ T)
private theorem exists_binSub {p q : P} (hpq : p ≠ q) (φ ψ : L.Term P) :
    ∃ σ : P → L.Term P, σ p = φ ∧ σ q = ψ := by
  classical exact ⟨fun x ↦ if x = p then φ else if x = q then ψ else .var x, by simp,
    by simp [hpq.symm]⟩
private theorem mem_arg {n} {f : L.Functions n} {ts i} {Ω : Set (L.Term P)}
    (h : Term.func f ts ∈ Term.setSubtermClosure Ω) : ts i ∈ Term.setSubtermClosure Ω :=
  Term.isSubterm_mem_setSubtermClosure
    ((Term.isSubterm_func_iff _ _ _).mpr (Or.inr ⟨i, Term.isSubterm_refl _⟩)) h
private theorem mem_un {f : L.Functions 1} {φ : L.Term P} {Ω}
    (h : Term.func f ![φ] ∈ Term.setSubtermClosure Ω) : φ ∈ Term.setSubtermClosure Ω :=
  mem_arg (i := 0) h
private theorem mem_bin {f : L.Functions 2} {φ ψ : L.Term P} {Ω}
    (h : Term.func f ![φ, ψ] ∈ Term.setSubtermClosure Ω) :
    φ ∈ Term.setSubtermClosure Ω ∧ ψ ∈ Term.setSubtermClosure Ω :=
  ⟨mem_arg (i := 0) h, mem_arg (i := 1) h⟩
private theorem sep_mem_S {sep : L.Term Unit} {Ω} {χ : L.Term P}
    (hχ : χ ∈ Term.setSubtermClosure Ω) : χ ∈ Term.sepSubtermClosure {Term.var (), sep} Ω ∧
    sep.applyUnary χ ∈ Term.sepSubtermClosure {Term.var (), sep} Ω :=
  ⟨Term.setSubtermClosure_subset_sepSubtermClosure _ Ω hχ,
    Term.mem_sepSubtermClosure_iff.mpr (Or.inr ⟨sep, Or.inr rfl, χ, hχ, rfl⟩)⟩
private theorem adequate_analytic_of_val [L.Structure (Fin 3)] {R : SetSetCalculus L P}
    {M : LogicalMatrix L (Fin 3)} {sep : L.Term Unit} (valOf : Set (L.Term P) → L.Term P → Fin 3)
    (hdes : ∀ T χ, valOf T χ ∈ M.designated ↔ χ ∈ T) (hfin : R.IsFinitary)
    (hsound : R.SoundForMatrix M) (hstep : ∀ Ω T,
      Unprov R (Term.sepSubtermClosure {Term.var (), sep} Ω) T → ∀ {k} (c : L.Functions k) ts,
      Term.func c ts ∈ Term.setSubtermClosure Ω →
      valOf T (Term.func c ts) = Structure.funMap c (fun i ↦ valOf T (ts i))) :
    R.AdequateForMatrix M ∧ R.IsThetaAnalytic {Term.var (), sep} := by
  have hp ⦃Φ Ψ : Set (L.Term P)⦄ (hM : M.setSetRel P Φ Ψ) :
      SetSetProvableIn R (Term.sepSubtermClosure {Term.var (), sep} (Φ ∪ Ψ)) Φ Ψ := by
    have hΦ := Set.subset_union_left.trans (Term.subset_setSubtermClosure (Φ ∪ Ψ))
    have hΨ := Set.subset_union_right.trans (Term.subset_setSubtermClosure (Φ ∪ Ψ))
    by_contra hn; obtain ⟨T, _, hT, hF, hu⟩ := exists_bounded_partition_of_not_provableIn hfin
      (hΦ.trans (Term.setSubtermClosure_subset_sepSubtermClosure _ _))
      (hΨ.trans (Term.setSubtermClosure_subset_sepSubtermClosure _ _)) hn
    have hr : ∀ ψ ∈ Term.setSubtermClosure (Φ ∪ Ψ), ψ.realize (valOf T ∘ .var) = valOf T ψ := by
      intro ψ h; induction ψ with | var _ => rfl | @func k c ts ih =>
        rw [Term.realize_func, hstep _ T hu c ts h]
        exact congrArg _ (funext fun i ↦ ih i (mem_arg h))
    obtain ⟨δ, hδ, hD⟩ := (LogicalMatrix.setSetRel_iff ..).mp hM (valOf T ∘ .var)
      fun γ hγ ↦ hr γ (hΦ hγ) ▸ (hdes T γ).mpr (hT hγ)
    exact (hF hδ).2 ((hdes T δ).mp (hr δ (hΨ hδ) ▸ hD))
  exact ⟨(SetSetCalculus.adequateForMatrix_iff_sound_and_complete ..).mpr ⟨hsound, fun _ _ hM ↦
    (hp hM).weaken (Set.subset_univ _) Set.Subset.rfl Set.Subset.rfl⟩,
    (SetSetCalculus.isThetaAnalytic_iff ..).mpr fun _ _ h ↦ hp (SetSetCalculus.sound hsound h)⟩
section
variable {R : SetSetCalculus L P} {S T : Set (L.Term P)}
private theorem fRule (hn : Unprov R S T) {r : SetSetRule L P} (hr : r ∈ R.schemas) (σ)
    (hp : ∀ γ ∈ r.premises, γ.subst σ ∈ T) (hc : ∀ δ ∈ r.conclusions, δ.subst σ ∈ S) :
    ∃ δ ∈ r.conclusions, δ.subst σ ∈ T :=
  mem_or_notMem_of_rule hn hr σ (fun _ ⟨_, h, e⟩ ↦ e ▸ hp _ h) (fun _ ⟨_, h, e⟩ ↦ e ▸ hc _ h)
private theorem f02 (hn : Unprov R S T) {a b a' b' : L.Term P} (hr : ⟨∅, {a, b}⟩ ∈ R.schemas) (σ)
    (h₁ : a' ∈ S) (h₂ : b' ∈ S)
    (e : a.subst σ = a' ∧ b.subst σ = b' := by
      simp +zetaDelta only [Term.subst, subst_mkUnaryTerm, subst_mkBinaryTerm, eq_self,
        and_self, *]) : a' ∈ T ∨ b' ∈ T := by
  rcases fRule hn hr σ (by simp) (fun _ h ↦ h.elim (· ▸ e.1.symm ▸ h₁) (· ▸ e.2.symm ▸ h₂)) with
    ⟨_, rfl | rfl, h⟩; exacts [Or.inl (e.1 ▸ h), Or.inr (e.2 ▸ h)]
private theorem f11 (hn : Unprov R S T) {a b a' b' : L.Term P} (hr : ⟨{a}, {b}⟩ ∈ R.schemas) (σ)
    (ha : a' ∈ T) (hb : b' ∈ S)
    (e : a.subst σ = a' ∧ b.subst σ = b' := by
      simp +zetaDelta only [Term.subst, subst_mkUnaryTerm, subst_mkBinaryTerm, eq_self,
        and_self, *]) : b' ∈ T :=
  have ⟨_, rfl, h⟩ := fRule hn hr σ (fun _ h ↦ h ▸ e.1.symm ▸ ha) (fun _ h ↦ h ▸ e.2.symm ▸ hb)
  e.2 ▸ h
private theorem f12 (hn : Unprov R S T) {a b c a' b' c' : L.Term P} (hr : ⟨{a}, {b, c}⟩ ∈ R.schemas)
    (σ) (ha : a' ∈ T) (h₁ : b' ∈ S) (h₂ : c' ∈ S)
    (e : a.subst σ = a' ∧ b.subst σ = b' ∧ c.subst σ = c' := by
      simp +zetaDelta only [Term.subst, subst_mkUnaryTerm, subst_mkBinaryTerm, eq_self,
        and_self, *]) : b' ∈ T ∨ c' ∈ T := by
  rcases fRule hn hr σ (fun _ h ↦ h ▸ e.1.symm ▸ ha) (fun _ h ↦ h.elim (· ▸ e.2.1.symm ▸ h₁)
    (· ▸ e.2.2.symm ▸ h₂)) with ⟨_, rfl | rfl, h⟩; exacts [Or.inl (e.2.1 ▸ h), Or.inr (e.2.2 ▸ h)]
private theorem f20 (hn : Unprov R S T) {a b a' b' : L.Term P} (hr : ⟨{a, b}, ∅⟩ ∈ R.schemas) (σ)
    (h₁ : a' ∈ T) (h₂ : b' ∈ T)
    (e : a.subst σ = a' ∧ b.subst σ = b' := by
      simp +zetaDelta only [Term.subst, subst_mkUnaryTerm, subst_mkBinaryTerm, eq_self,
        and_self, *]) : False :=
  (fRule hn hr σ (fun _ h ↦ h.elim (· ▸ e.1.symm ▸ h₁) (· ▸ e.2.symm ▸ h₂))
    (by simp)).choose_spec.1
private theorem f21 (hn : Unprov R S T) {a b c a' b' c' : L.Term P} (hr : ⟨{a, b}, {c}⟩ ∈ R.schemas)
    (σ) (h₁ : a' ∈ T) (h₂ : b' ∈ T) (hc : c' ∈ S)
    (e : a.subst σ = a' ∧ b.subst σ = b' ∧ c.subst σ = c' := by
      simp +zetaDelta only [Term.subst, subst_mkUnaryTerm, subst_mkBinaryTerm, eq_self,
        and_self, *]) : c' ∈ T :=
  have ⟨_, rfl, h⟩ := fRule hn hr σ (fun _ h ↦ h.elim (· ▸ e.1.symm ▸ h₁) (· ▸ e.2.1.symm ▸ h₂))
    (fun _ h ↦ h ▸ e.2.2.symm ▸ hc); e.2.2 ▸ h
end
private noncomputable def valD (d2 : Bool) (T : Set (L.Term P)) (neg : L.Term P → L.Term P)
    (χ : L.Term P) : Fin 3 := have := Classical.propDecidable
  if d2 then (if χ ∉ T then 0 else if neg χ ∈ T then 1 else 2)
  else (if χ ∈ T then 2 else if neg χ ∈ T then 0 else 1)
section
variable {T : Set (L.Term P)} {neg : L.Term P → L.Term P}
private theorem valD1_raw (χ : L.Term P) : (χ ∈ T ↔ valD false T neg χ = 2) ∧
    (χ ∉ T ∧ neg χ ∈ T ↔ valD false T neg χ = 0) := by
  dsimp only [valD]; by_cases h1 : χ ∈ T <;> by_cases h2 : neg χ ∈ T <;> simp [h1, h2]
private theorem valD_mem_desOne {χ : L.Term P} : valD false T neg χ ∈ desOne ↔ χ ∈ T :=
  (mem_desOne_iff ..).trans (valOne_eq ▸ (valD1_raw χ).1.symm)
private theorem valD_mem_desTwo {χ : L.Term P} : valD true T neg χ ∈ desTwo ↔ χ ∈ T := by
  dsimp only [valD]; rw [mem_desTwo_iff, valHalf_eq, valOne_eq]
  by_cases h : χ ∈ T <;> by_cases h' : neg χ ∈ T <;> simp [h, h']
private theorem valD1_iff {χ : L.Term P} (hno : ¬ (χ ∈ T ∧ neg χ ∈ T)) :
    (χ ∈ T ↔ valD false T neg χ = 2) ∧ (neg χ ∈ T ↔ valD false T neg χ = 0) :=
  ⟨(valD1_raw χ).1, (and_iff_right_of_imp fun hn h ↦ hno ⟨h, hn⟩).symm.trans (valD1_raw χ).2⟩
private theorem valD2_iff {χ : L.Term P} (hem : χ ∈ T ∨ neg χ ∈ T) :
    (χ ∈ T ↔ valD true T neg χ ≠ 0) ∧ (neg χ ∈ T ↔ valD true T neg χ ≠ 2) := by
  dsimp only [valD]; by_cases h1 : χ ∈ T <;> by_cases h2 : neg χ ∈ T <;> simp_all
private theorem valD_eq {d2 : Bool} {χ : L.Term P} {y : Fin 3}
    (h1 : χ ∈ T ↔ (if d2 then y ≠ 0 else y = 2))
    (h2 : (if d2 then χ ∈ T ∧ y ≠ 0 else χ ∉ T ∧ y ≠ 2) → (neg χ ∈ T ↔ if d2 then y = 1 else
      y = 0)) : valD d2 T neg χ = y := by
  cases d2 <;> dsimp only [valD] at * <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢ <;>
    by_cases h : χ ∈ T <;> fin_cases y <;> simp_all
end
private theorem fin3_univ_val : ({valOne, valZero, valHalf} : Set (Fin 3)) = Set.univ := by
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  fin_cases x <;> decide
private theorem monadic_of_sep_desOne [L.Structure (Fin 3)] {M : LogicalMatrix L (Fin 3)}
    (hD : M.designated = desOne) {sep : L.Term Unit} (hsep : M.IsSeparator sep valZero valHalf) :
    M.IsSeparator sep valZero valHalf ∧ M.Separates {Term.var (), sep} ∧ M.IsMonadic :=
  have h := isMonadic_iff_exists_separator (hD.trans desOne_def) fin3_univ_val
  ⟨hsep, h.1 sep hsep, h.2.mpr ⟨sep, hsep⟩⟩
section TagHelpers
variable {tag : ThreeValLogicTag} {hN : hasUnarySym tag .neg = true}
private abbrev tagS (tag : ThreeValLogicTag) (hN : hasUnarySym tag .neg = true)
    (Ω : Set ((logicLanguage tag).Term P)) :=
  Term.sepSubtermClosure {Term.var (), mkUnaryTerm .neg hN (Term.var ())} Ω
private abbrev tagUnprov (R : SetSetCalculus (logicLanguage tag) P)
    (hN : hasUnarySym tag .neg = true) (Ω T) := Unprov R (tagS tag hN Ω) T
private theorem neg_mem_S {Ω} {χ : (logicLanguage tag).Term P}
    (hχ : χ ∈ Term.setSubtermClosure Ω) :
    χ ∈ tagS tag hN Ω ∧ mkUnaryTerm .neg hN χ ∈ tagS tag hN Ω := by
  have h := sep_mem_S (sep := mkUnaryTerm .neg hN (.var ())) hχ
  rwa [Term.applyUnary_def, subst_mkUnaryTerm, Term.subst] at h
private theorem tag_em {R : SetSetCalculus (logicLanguage tag) P} {p : P}
    (hem : ⟨∅, {Term.var p, mkUnaryTerm .neg hN (Term.var p)}⟩ ∈ R.schemas) {Ω T}
    (hnot : tagUnprov R hN Ω T) {χ} (hχ : χ ∈ Term.setSubtermClosure Ω) :
    χ ∈ T ∨ mkUnaryTerm .neg hN χ ∈ T := have s := neg_mem_S (hN := hN) hχ
  f02 (a := Term.var p) (b := mkUnaryTerm .neg hN (Term.var p)) hnot hem (fun _ ↦ χ) s.1 s.2
private theorem tag_no {R : SetSetCalculus (logicLanguage tag) P} {p : P}
    (hno : ⟨{Term.var p, mkUnaryTerm .neg hN (Term.var p)}, ∅⟩ ∈ R.schemas) {Ω T}
    (hnot : tagUnprov R hN Ω T) (χ : (logicLanguage tag).Term P)
    (_ : χ ∈ Term.setSubtermClosure Ω) :
    ¬ (χ ∈ T ∧ mkUnaryTerm .neg hN χ ∈ T) := fun ⟨h1, h2⟩ ↦ f20 hnot hno (fun _ ↦ χ) h1 h2
private theorem tag_no' {R : SetSetCalculus (logicLanguage tag) P} {p : P}
    (hno : ⟨{mkUnaryTerm .neg hN (Term.var p), Term.var p}, ∅⟩ ∈ R.schemas) {Ω T}
    (hnot : tagUnprov R hN Ω T) (χ : (logicLanguage tag).Term P)
    (_ : χ ∈ Term.setSubtermClosure Ω) :
    ¬ (χ ∈ T ∧ mkUnaryTerm .neg hN χ ∈ T) := fun ⟨h1, h2⟩ ↦ f20 hnot hno (fun _ ↦ χ) h2 h1
end TagHelpers
end PartitionEngine
private def listToSet {α : Type*} : List α → Set α
  | [] => ∅
  | [a] => {a}
  | a :: l => insert a (listToSet l)

private theorem mem_listToSet_iff {α : Type*} {x : α} {l : List α} :
    x ∈ listToSet l ↔ x ∈ l := by
  induction l with
  | nil => simp [listToSet]
  | cons a t ih =>
    cases t with
    | nil => simp [listToSet]
    | cons b t' => simp [listToSet, ih]

private def binLitTerm {P : Type w} {tag : ThreeValLogicTag}
    (hN : hasUnarySym tag .neg = true) (b : BinarySym) (hB : hasBinarySym tag b = true)
    (φ ψ : (logicLanguage tag).Term P) : Fin 6 → (logicLanguage tag).Term P
  | 0 => φ
  | 1 => mkUnaryTerm .neg hN φ
  | 2 => ψ
  | 3 => mkUnaryTerm .neg hN ψ
  | 4 => mkBinaryTerm b hB φ ψ
  | 5 => mkUnaryTerm .neg hN (mkBinaryTerm b hB φ ψ)

private def binLitHolds (d2 : Bool) (x y z : Fin 3) : Fin 6 → Bool
  | 0 => if d2 then decide (x ≠ 0) else decide (x = 2)
  | 1 => if d2 then decide (x ≠ 2) else decide (x = 0)
  | 2 => if d2 then decide (y ≠ 0) else decide (y = 2)
  | 3 => if d2 then decide (y ≠ 2) else decide (y = 0)
  | 4 => if d2 then decide (z ≠ 0) else decide (z = 2)
  | 5 => if d2 then decide (z ≠ 2) else decide (z = 0)

private theorem solveBin {P : Type w} {tag : ThreeValLogicTag}
    {hN : hasUnarySym tag .neg = true} {b : BinarySym} {hB : hasBinarySym tag b = true}
    {d2 : Bool} {R : SetSetCalculus (logicLanguage tag) P} {Ω T}
    (hside : ∀ {χ}, χ ∈ Term.setSubtermClosure Ω →
      (χ ∈ T ↔ (if d2 then valD d2 T (mkUnaryTerm .neg hN) χ ≠ 0 else
        valD d2 T (mkUnaryTerm .neg hN) χ = 2)) ∧
      (mkUnaryTerm .neg hN χ ∈ T ↔ (if d2 then valD d2 T (mkUnaryTerm .neg hN) χ ≠ 2 else
        valD d2 T (mkUnaryTerm .neg hN) χ = 0)))
    (hnot : tagUnprov R hN Ω T) {p q : P} (hpq : p ≠ q) {φ ψ}
    (hc : mkBinaryTerm b hB φ ψ ∈ Term.setSubtermClosure Ω)
    (rs : List (List (Fin 6) × List (Fin 6)))
    (hrs : ∀ r ∈ rs,
      ⟨listToSet (r.1.map (binLitTerm hN b hB (.var p) (.var q))),
       listToSet (r.2.map (binLitTerm hN b hB (.var p) (.var q)))⟩ ∈ R.schemas)
    (target : Fin 3 → Fin 3 → Fin 3)
    (hdec : ∀ x y z : Fin 3,
      (∀ r ∈ rs, (∀ i ∈ r.1, binLitHolds d2 x y z i = true) →
        ∃ j ∈ r.2, binLitHolds d2 x y z j = true) → z = target x y) :
    valD d2 T (mkUnaryTerm (α := P) .neg hN) (mkBinaryTerm b hB φ ψ) =
      target (valD d2 T (mkUnaryTerm (α := P) .neg hN) φ)
        (valD d2 T (mkUnaryTerm (α := P) .neg hN) ψ) := by
  obtain ⟨σ, hp, hq⟩ := exists_binSub hpq φ ψ
  have s0 := neg_mem_S (hN := hN) (mem_bin hc).1
  have s1 := neg_mem_S (hN := hN) (mem_bin hc).2
  have sb := neg_mem_S (hN := hN) hc
  have hsub : ∀ i : Fin 6,
      (binLitTerm hN b hB (.var p) (.var q) i).subst σ = binLitTerm hN b hB φ ψ i := by
    intro i; fin_cases i <;>
      simp [binLitTerm, Term.subst, subst_mkUnaryTerm, subst_mkBinaryTerm, hp, hq]
  have hmemS : ∀ i : Fin 6, binLitTerm hN b hB φ ψ i ∈ tagS tag hN Ω := by
    intro i; fin_cases i <;> simp only [binLitTerm]
    exacts [s0.1, s0.2, s1.1, s1.2, sb.1, sb.2]
  obtain ⟨a1, a2⟩ := hside (mem_bin hc).1
  obtain ⟨b1, b2⟩ := hside (mem_bin hc).2
  obtain ⟨c1, c2⟩ := hside hc
  have hholds : ∀ i : Fin 6, binLitTerm hN b hB φ ψ i ∈ T ↔
      binLitHolds d2 (valD d2 T (mkUnaryTerm .neg hN) φ)
        (valD d2 T (mkUnaryTerm .neg hN) ψ)
        (valD d2 T (mkUnaryTerm .neg hN) (mkBinaryTerm b hB φ ψ)) i = true := by
    intro i; fin_cases i <;> cases d2 <;>
      simp [binLitTerm, binLitHolds, a1, a2, b1, b2, c1, c2]
  refine hdec _ _ _ fun r hr hpre ↦ ?_
  have ⟨δ, hδ, hδT⟩ := fRule hnot (hrs r hr) σ
    (fun γ hγ ↦ by
      rw [mem_listToSet_iff, List.mem_map] at hγ
      rcases hγ with ⟨i, hi, rfl⟩
      rw [hsub i, hholds i]; exact hpre i hi)
    (fun δ hδ ↦ by
      rw [mem_listToSet_iff, List.mem_map] at hδ
      rcases hδ with ⟨j, _, rfl⟩
      rw [hsub j]; exact hmemS j)
  rw [mem_listToSet_iff, List.mem_map] at hδ
  rcases hδ with ⟨j, hj, rfl⟩
  rw [hsub j, hholds j] at hδT
  exact ⟨j, hj, hδT⟩

private theorem solveBin1 {P : Type w} {tag : ThreeValLogicTag}
    {hN : hasUnarySym tag .neg = true} {b : BinarySym} {hB : hasBinarySym tag b = true}
    {R : SetSetCalculus (logicLanguage tag) P} {Ω T}
    (hno : ∀ χ ∈ Term.setSubtermClosure Ω, ¬ (χ ∈ T ∧ mkUnaryTerm .neg hN χ ∈ T))
    (hnot : tagUnprov R hN Ω T) {p q : P} (hpq : p ≠ q) {φ ψ}
    (hc : mkBinaryTerm b hB φ ψ ∈ Term.setSubtermClosure Ω)
    (rs : List (List (Fin 6) × List (Fin 6)))
    (hrs : ∀ r ∈ rs,
      ⟨listToSet (r.1.map (binLitTerm hN b hB (.var p) (.var q))),
       listToSet (r.2.map (binLitTerm hN b hB (.var p) (.var q)))⟩ ∈ R.schemas)
    (target : Fin 3 → Fin 3 → Fin 3)
    (hdec : ∀ x y z : Fin 3,
      (∀ r ∈ rs, (∀ i ∈ r.1, binLitHolds false x y z i = true) →
        ∃ j ∈ r.2, binLitHolds false x y z j = true) → z = target x y) :
    valD false T (mkUnaryTerm (α := P) .neg hN) (mkBinaryTerm b hB φ ψ) =
      target (valD false T (mkUnaryTerm (α := P) .neg hN) φ)
        (valD false T (mkUnaryTerm (α := P) .neg hN) ψ) :=
  solveBin (fun hχ ↦ valD1_iff (hno _ hχ)) hnot hpq hc rs hrs target hdec

private theorem solveBin2 {P : Type w} {tag : ThreeValLogicTag}
    {hN : hasUnarySym tag .neg = true} {b : BinarySym} {hB : hasBinarySym tag b = true}
    {R : SetSetCalculus (logicLanguage tag) P} {p' : P}
    (hem : ⟨∅, {Term.var p', mkUnaryTerm .neg hN (Term.var p')}⟩ ∈ R.schemas)
    {Ω T} (hnot : tagUnprov R hN Ω T) {p q : P} (hpq : p ≠ q) {φ ψ}
    (hc : mkBinaryTerm b hB φ ψ ∈ Term.setSubtermClosure Ω)
    (rs : List (List (Fin 6) × List (Fin 6)))
    (hrs : ∀ r ∈ rs,
      ⟨listToSet (r.1.map (binLitTerm hN b hB (.var p) (.var q))),
       listToSet (r.2.map (binLitTerm hN b hB (.var p) (.var q)))⟩ ∈ R.schemas)
    (target : Fin 3 → Fin 3 → Fin 3)
    (hdec : ∀ x y z : Fin 3,
      (∀ r ∈ rs, (∀ i ∈ r.1, binLitHolds true x y z i = true) →
        ∃ j ∈ r.2, binLitHolds true x y z j = true) → z = target x y) :
    valD true T (mkUnaryTerm (α := P) .neg hN) (mkBinaryTerm b hB φ ψ) =
      target (valD true T (mkUnaryTerm (α := P) .neg hN) φ)
        (valD true T (mkUnaryTerm (α := P) .neg hN) ψ) :=
  solveBin (fun hχ ↦ valD2_iff (tag_em hem hnot hχ)) hnot hpq hc rs hrs target hdec

section TagHelpers2
variable {P : Type w} {tag : ThreeValLogicTag} {hN : hasUnarySym tag .neg = true}
private def lukNegRuleSet (tag : ThreeValLogicTag) (hN : hasUnarySym tag .neg = true) (p : P) :
    Set (SetSetRule (logicLanguage tag) P) :=
  let vp := Term.var p; let neg := mkUnaryTerm (tag := tag) (α := P) .neg hN
  { ⟨{vp}, {neg (neg vp)}⟩, ⟨{neg (neg vp)}, {vp}⟩, ⟨{vp, neg vp}, ∅⟩ }
private def andOrRuleSet (isOr : Bool) (tag : ThreeValLogicTag) (hN : hasUnarySym tag .neg = true)
    (b : BinarySym) (hB : hasBinarySym tag b = true) (p q : P) :
    Set (SetSetRule (logicLanguage tag) P) :=
  let vp := Term.var p; let vq := Term.var q; let neg := mkUnaryTerm (tag := tag) (α := P) .neg hN
  let op := mkBinaryTerm (tag := tag) (α := P) b hB
  if isOr then { ⟨{vp}, {op vp vq}⟩, ⟨{vq}, {op vp vq}⟩, ⟨{op vp vq}, {vp, vq}⟩,
    ⟨{neg vp, neg vq}, {neg (op vp vq)}⟩, ⟨{neg (op vp vq)}, {neg vp}⟩,
    ⟨{neg (op vp vq)}, {neg vq}⟩ }
  else { ⟨{vp, vq}, {op vp vq}⟩, ⟨{op vp vq}, {vp}⟩, ⟨{op vp vq}, {vq}⟩,
    ⟨{neg (op vp vq)}, {neg vp, neg vq}⟩, ⟨{neg vp}, {neg (op vp vq)}⟩,
    ⟨{neg vq}, {neg (op vp vq)}⟩ }
private theorem lukNegRuleSet_fin {p : P} : ∀ r ∈ lukNegRuleSet tag hN p,
    r.premises.Finite ∧ r.conclusions.Finite := by
  rintro r (rfl | rfl | rfl) <;> exact ⟨by simp, by simp⟩
private theorem andOrRuleSet_fin {isOr : Bool} {b hB p q} : ∀ r ∈ andOrRuleSet (P := P) isOr tag
    hN b hB p q, r.premises.Finite ∧ r.conclusions.Finite := by
  cases isOr <;> (rintro r (rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by simp, by simp⟩)
private theorem lukNegRuleSet_sound {D : Set (Fin 3)} {p : P} (h : ∀ x : Fin 3,
    (evalUnarySym tag .neg (evalUnarySym tag .neg x) ∈ D ↔ x ∈ D) ∧
    (x ∈ D → evalUnarySym tag .neg x ∉ D)) {r} (hr : r ∈ lukNegRuleSet tag hN p) :
    LogicalMatrix.setSetRel ⟨D⟩ P r.premises r.conclusions := by
  rw [LogicalMatrix.setSetRel_iff]; intro v; obtain ⟨_, _⟩ := h (v p)
  rcases hr with rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      forall_eq_or_imp, forall_eq, false_and, exists_eq_left, realize_mkUnaryTerm,
      Term.realize_var, *] <;> tauto
private theorem andOrRuleSet_sound {isOr : Bool} {D : Set (Fin 3)} {b hB p q} (h : ∀ x y : Fin 3,
    (evalBinarySym tag b x y ∈ D ↔ if isOr then x ∈ D ∨ y ∈ D else x ∈ D ∧ y ∈ D) ∧
    (evalUnarySym tag .neg (evalBinarySym tag b x y) ∈ D ↔ if isOr then
      evalUnarySym tag .neg x ∈ D ∧ evalUnarySym tag .neg y ∈ D else
      evalUnarySym tag .neg x ∈ D ∨ evalUnarySym tag .neg y ∈ D)) {r}
    (hr : r ∈ andOrRuleSet (P := P) isOr tag hN b hB p q) :
    LogicalMatrix.setSetRel ⟨D⟩ P r.premises r.conclusions := by
  rw [LogicalMatrix.setSetRel_iff]; intro v; obtain ⟨h1, h2⟩ := h (v p) (v q)
  cases isOr <;> simp only [andOrRuleSet, Bool.false_eq_true, ↓reduceIte] at hr h1 h2 <;>
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
      exists_eq_or_imp, exists_eq_left, realize_mkUnaryTerm, realize_mkBinaryTerm,
      Term.realize_var, *] <;> tauto
private theorem adequate_analytic_tag {R : SetSetCalculus (logicLanguage tag) P}
    {M : LogicalMatrix (logicLanguage tag) (Fin 3)}
    (valOf : Set ((logicLanguage tag).Term P) → (logicLanguage tag).Term P → Fin 3)
    (hdes : ∀ T χ, valOf T χ ∈ M.designated ↔ χ ∈ T) (hfin : R.IsFinitary)
    (hsound : R.SoundForMatrix M) (hdiam : hasUnarySym tag .diam = false)
    (hbul : hasBinarySym tag .bullet = false) (hneg : ∀ {Ω T}, tagUnprov R hN Ω T → ∀ φ,
      mkUnaryTerm .neg hN φ ∈ Term.setSubtermClosure Ω → valOf T (mkUnaryTerm .neg hN φ) =
      evalUnarySym tag .neg (valOf T φ)) (hbinary : ∀ {Ω T}, tagUnprov R hN Ω T →
      ∀ s (hs : hasBinarySym tag s = true) φ ψ, mkBinaryTerm s hs φ ψ ∈ Term.setSubtermClosure Ω →
      valOf T (mkBinaryTerm s hs φ ψ) = evalBinarySym tag s (valOf T φ) (valOf T ψ)) :
    R.AdequateForMatrix M ∧
      R.IsThetaAnalytic {Term.var (), mkUnaryTerm .neg hN (Term.var ())} := by
  refine adequate_analytic_of_val valOf hdes hfin hsound fun Ω T hnot {k} c ts hc ↦ ?_
  match k, c with
  | 0, e | _ + 3, e => nomatch e | 1, ⟨.diam, hs⟩ => exact (Bool.false_ne_true (hdiam ▸ hs)).elim
  | 1, ⟨.neg, hs⟩ =>
    rw [show Term.func (L := logicLanguage tag) (l := 1) ⟨.neg, hs⟩ ts = mkUnaryTerm .neg hN
      (ts 0) from congrArg _ (funext fun i ↦ by fin_cases i; rfl)] at hc ⊢
    exact (hneg hnot _ hc).trans (funMap_unary (tag := tag) (f := (⟨.neg, hs⟩ :
      (logicLanguage tag).Functions 1)) (args := fun i ↦ valOf T (ts i))).symm
  | 2, ⟨s, hs⟩ => cases s with
    | bullet => exact (Bool.false_ne_true (hbul ▸ hs)).elim
    | conj | disj | imp =>
      rw [show Term.func (L := logicLanguage tag) (l := 2) ⟨_, hs⟩ ts = mkBinaryTerm _ hs (ts 0)
        (ts 1) from congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)] at hc ⊢
      exact (hbinary hnot _ hs _ _ hc).trans (funMap_binary (tag := tag)
        (f := (⟨_, hs⟩ : (logicLanguage tag).Functions 2)) (args := fun i ↦ valOf T (ts i))).symm
private theorem step_lukNeg_des {d2 : Bool} {R : SetSetCalculus (logicLanguage tag) P}
    {r1 r2 r3 : SetSetRule (logicLanguage tag) P} (hr1 : r1 ∈ R.schemas) (hr2 : r2 ∈ R.schemas)
    (hr3 : r3 ∈ R.schemas) {p : P} (e1 : r1 = ⟨{Term.var p}, {mkUnaryTerm .neg hN (mkUnaryTerm
      .neg hN (.var p))}⟩) (e2 : r2 = ⟨{mkUnaryTerm .neg hN (mkUnaryTerm .neg hN (.var p))},
      {Term.var p}⟩) (e3 : r3 = (if d2 then ⟨∅, {Term.var p, mkUnaryTerm .neg hN (.var p)}⟩ else
      ⟨{Term.var p, mkUnaryTerm .neg hN (.var p)}, ∅⟩)) {Ω T} (hnot : tagUnprov R hN Ω T) {φ}
    (hψ : mkUnaryTerm .neg hN φ ∈ Term.setSubtermClosure Ω) :
    valD d2 T (mkUnaryTerm (α := P) .neg hN) (mkUnaryTerm .neg hN φ) =
      lukNeg (valD d2 T (mkUnaryTerm (α := P) .neg hN) φ) := by
  let neg := mkUnaryTerm (tag := tag) (α := P) .neg hN; have hu := mem_un hψ
  have sφ := neg_mem_S (hN := hN) hu; have snφ := neg_mem_S (hN := hN) hψ; subst e1 e2
  have hnn : neg (neg φ) ∈ T ↔ φ ∈ T :=
    ⟨fun h ↦ f11 hnot hr2 (fun _ ↦ φ) h sφ.1, fun h ↦ f11 hnot hr1 (fun _ ↦ φ) h snφ.2⟩
  cases d2
  · simp only [Bool.false_eq_true, ↓reduceIte] at e3
    obtain ⟨hc2, hc0⟩ := valD1_iff (T := T) (neg := neg) (tag_no (e3 ▸ hr3) hnot φ hu)
    refine valD_eq (by rw [hc0]; generalize valD false T neg φ = x; fin_cases x <;> decide)
      fun _ ↦ by rw [hnn, hc2]; generalize valD false T neg φ = x; fin_cases x <;> decide
  · simp only [↓reduceIte] at e3
    obtain ⟨hT, hN'⟩ := valD2_iff (neg := neg) (tag_em (e3 ▸ hr3) hnot hu)
    refine valD_eq (by rw [hN']; generalize valD true T neg φ = x; fin_cases x <;> decide)
      fun ⟨_, hx0⟩ ↦ by
        rw [hnn, hT]; revert hx0; generalize valD true T neg φ = x; fin_cases x <;> decide
private theorem step_andOr {isOr : Bool} {b : BinarySym} {hB : hasBinarySym tag b = true}
    {R : SetSetCalculus (logicLanguage tag) P} {p q : P} (hpq : p ≠ q)
    (hsub : andOrRuleSet isOr tag hN b hB p q ⊆ R.schemas) {Ω T}
    (hno : ∀ χ ∈ Term.setSubtermClosure Ω, ¬ (χ ∈ T ∧ mkUnaryTerm .neg hN χ ∈ T))
    (hnot : tagUnprov R hN Ω T) {φ ψ} (hc : mkBinaryTerm b hB φ ψ ∈ Term.setSubtermClosure Ω) :
    valD false T (mkUnaryTerm (α := P) .neg hN) (mkBinaryTerm b hB φ ψ) = (if isOr then lukDisj
      else lukConj) (valD false T (mkUnaryTerm (α := P) .neg hN) φ) (valD false T (mkUnaryTerm
      (α := P) .neg hN) ψ) := by
  cases isOr <;> simp only [andOrRuleSet, Bool.false_eq_true, ↓reduceIte, Set.insert_subset_iff,
    Set.singleton_subset_iff] at hsub ⊢ <;> obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hsub
  · exact solveBin1 hno hnot hpq hc
      [([0, 2], [4]), ([4], [0]), ([4], [2]), ([5], [1, 3]), ([1], [5]), ([3], [5])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨r1, r2, r3, r4, r5, r6⟩)
      lukConj (by decide)
  · exact solveBin1 hno hnot hpq hc
      [([0], [4]), ([2], [4]), ([4], [0, 2]), ([1, 3], [5]), ([5], [1]), ([5], [3])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨r1, r2, r3, r4, r5, r6⟩)
      lukDisj (by decide)
private theorem adequate_desOne_lukFrag {hN : hasUnarySym tag .neg = true}
    {hC : hasBinarySym tag .conj = true} {hD : hasBinarySym tag .disj = true}
    (hI : hasBinarySym tag .imp = true) (hDes : logicDesignated tag = desOne)
    (htag : hasUnarySym tag .diam = false ∧ hasBinarySym tag .bullet = false ∧
      evalUnarySym tag .neg = lukNeg ∧ evalBinarySym tag .conj = lukConj ∧
      evalBinarySym tag .disj = lukDisj) {p q : P} (hpq : p ≠ q)
    {extra : Set (SetSetRule (logicLanguage tag) P)}
    (hexFin : ∀ r ∈ extra, r.premises.Finite ∧ r.conclusions.Finite)
    (hexSound : ∀ r ∈ extra, LogicalMatrix.setSetRel ⟨desOne⟩ P r.premises r.conclusions)
    {R : SetSetCalculus (logicLanguage tag) P} (hR : R.schemas = lukNegRuleSet tag hN p ∪
      andOrRuleSet false tag hN .conj hC p q ∪ andOrRuleSet true tag hN .disj hD p q ∪ extra)
    (hexStep : ∀ {Ω T}, (∀ χ ∈ Term.setSubtermClosure Ω, ¬ (χ ∈ T ∧ mkUnaryTerm .neg hN χ ∈ T)) →
      tagUnprov R hN Ω T → ∀ φ ψ, mkBinaryTerm .imp hI φ ψ ∈ Term.setSubtermClosure Ω →
        valD false T (mkUnaryTerm .neg hN) (mkBinaryTerm .imp hI φ ψ) = evalBinarySym tag .imp
          (valD false T (mkUnaryTerm .neg hN) φ) (valD false T (mkUnaryTerm .neg hN) ψ)) :
    R.IsFinitary ∧ R.AdequateForMatrix (logicMatrix tag) ∧
      R.IsThetaAnalytic {Term.var (), mkUnaryTerm .neg hN (Term.var ())} := by
  obtain ⟨hdiam, hbul, hneg, hconj, hdisj⟩ := htag
  have hfin : R.IsFinitary := fun r hr ↦ by
    rw [hR] at hr; rcases hr with (((h | h) | h) | h)
    exacts [lukNegRuleSet_fin r h, andOrRuleSet_fin r h, andOrRuleSet_fin r h, hexFin r h]
  have hsound : R.SoundForMatrix (logicMatrix tag) := fun r hr ↦ by
    rw [hR] at hr; rw [logicMatrix_def, hDes]; rcases hr with (((hr | hr) | hr) | hr)
    · exact lukNegRuleSet_sound
        (fun x ↦ by simp only [mem_desOne_iff, hneg]; fin_cases x <;> decide) hr
    · exact andOrRuleSet_sound
        (fun x y ↦ by simp only [mem_desOne_iff, hneg, hconj]; fin_cases x <;> fin_cases y <;>
          decide) hr
    · exact andOrRuleSet_sound
        (fun x y ↦ by simp only [mem_desOne_iff, hneg, hdisj]; fin_cases x <;> fin_cases y <;>
          decide) hr
    · exact hexSound r hr
  have hsubN : lukNegRuleSet tag hN p ⊆ R.schemas := fun _ h ↦ hR ▸ Or.inl (Or.inl (Or.inl h))
  refine ⟨hfin, adequate_analytic_tag (fun T ↦ valD false T (mkUnaryTerm .neg hN))
    (fun _ _ ↦ by rw [logicMatrix_designated, hDes, valD_mem_desOne]) hfin hsound hdiam hbul
    (fun hnot _ hψ ↦ hneg ▸ step_lukNeg_des (hsubN (Or.inl rfl)) (hsubN (Or.inr (Or.inl rfl)))
      (hsubN (Or.inr (Or.inr rfl))) rfl rfl rfl hnot hψ) fun {Ω T} hnot s hs φ ψ hψ ↦ ?_⟩
  have hno := tag_no (hsubN (Or.inr (Or.inr rfl))) hnot
  cases s with
  | bullet => exact (Bool.false_ne_true (hbul ▸ hs)).elim
  | imp => exact hexStep hno hnot φ ψ hψ
  | conj => exact hconj ▸ step_andOr (isOr := false) hpq (hR.symm ▸ fun _ h ↦
      Or.inl (Or.inl (Or.inr h))) hno hnot hψ
  | disj => exact hdisj ▸ step_andOr (isOr := true) hpq (hR.symm ▸ fun _ h ↦
      Or.inl (Or.inr h)) hno hnot hψ
end TagHelpers2

section LukNegExample
variable {P : Type w}
/-- Streamlined 3-rule $\textsc{Set-Set}$ calculus $\mathsf{R}^{\neg_{\mathbf{\L_3}}}$ for
Łukasiewicz negation (`MultipleConclusionCalculi.tex`, lines 1150–1155). -/
def lukNegStreamlinedCalculus (p : P) : SetSetCalculus (logicLanguage .lukNegFrag) P where
  schemas := lukNegRuleSet .lukNegFrag (by decide) p
/-- Explicit rule-schema set of `lukNegStreamlinedCalculus p`. -/
theorem schemas_lukNegStreamlinedCalculus (p : P) : (lukNegStreamlinedCalculus p).schemas =
    let vp := Term.var p; let neg := mkUnaryTerm (tag := .lukNegFrag) (α := P) .neg (by decide)
    { ⟨{vp}, {neg (neg vp)}⟩, ⟨{neg (neg vp)}, {vp}⟩, ⟨{vp, neg vp}, ∅⟩ } := by rfl
/-- Finitariness, adequacy, and $\{p, \neg p\}$-analyticity of `lukNegStreamlinedCalculus p`. -/
theorem lukNegStreamlinedCalculus_adequate_and_analytic (p : P) :
    (lukNegStreamlinedCalculus p).IsFinitary ∧ (lukNegStreamlinedCalculus p).AdequateForMatrix
      (logicMatrix .lukNegFrag) ∧ (lukNegStreamlinedCalculus p).IsThetaAnalytic
      {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} :=
  ⟨lukNegRuleSet_fin, adequate_analytic_tag (fun T ↦ valD false T (mkUnaryTerm .neg (by decide)))
    (fun _ _ ↦ by rw [logicMatrix_designated, logicDesignated_lukNegFrag, valD_mem_desOne])
    lukNegRuleSet_fin (fun _ hr ↦ logicMatrix_def _ ▸ logicDesignated_lukNegFrag ▸
      lukNegRuleSet_sound (fun x ↦ by simp only [mem_desOne_iff]; fin_cases x <;> decide) hr)
    rfl rfl (fun hnot _ hψ ↦ step_lukNeg_des (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)) rfl rfl rfl hnot hψ)
    (fun _ s hs _ _ _ ↦ by cases s <;> exact (Bool.false_ne_true hs).elim)⟩

/-- Explicit generation and `(S1)` + `(S4)` streamlining of the monadic calculus for
`logicMatrix .lukNegFrag` (`MultipleConclusionCalculi.tex`,
lines 1131–1155). -/
theorem lukNeg_generated_streamlines (P : Type w) [Infinite P] :
    let sep := mkUnaryTerm (tag := .lukNegFrag) (α := Unit) .neg (by decide) (Term.var ())
    let Rgen := monadicThreeValCalculus (logicMatrix .lukNegFrag) valOne sep P
    let p₀ := Infinite.natEmbedding P 0
    let vp : (logicLanguage .lukNegFrag).Term P := Term.var p₀
    let neg := mkUnaryTerm (tag := .lukNegFrag) (α := P) .neg (by decide)
    let r_t_negp : SetSetRule (logicLanguage .lukNegFrag) P := ⟨{vp}, {neg (neg vp)}⟩
    let r_t_p : SetSetRule (logicLanguage .lukNegFrag) P := ⟨{neg vp, vp}, ∅⟩
    let r_u_p : SetSetRule (logicLanguage .lukNegFrag) P := ⟨{neg vp}, {vp, neg vp}⟩
    let r_u_negp : SetSetRule (logicLanguage .lukNegFrag) P := ⟨{neg (neg vp)}, {vp, neg vp}⟩
    let r_f_p : SetSetRule (logicLanguage .lukNegFrag) P := ⟨{neg vp}, {neg vp, vp}⟩
    Rgen.schemas = {r_t_negp, r_t_p, r_u_p, r_u_negp, r_f_p} ∧ (removeOverlap Rgen).replace
      r_u_negp ⟨{neg (neg vp)}, {vp}⟩ = lukNegStreamlinedCalculus p₀ ∧ SetSetProvable
      (lukNegStreamlinedCalculus p₀) = SetSetProvable Rgen ∧ (lukNegStreamlinedCalculus
      p₀).AdequateForMatrix (logicMatrix .lukNegFrag) ∧
      (lukNegStreamlinedCalculus p₀).IsThetaAnalytic {Term.var (), sep} := by
  intro sep Rgen p₀ vp neg r_t_negp r_t_p r_u_p r_u_negp r_f_p
  let M := logicMatrix .lukNegFrag; let vars := Infinite.natEmbedding P
  let cNeg : (logicLanguage .lukNegFrag).Functions 1 := ⟨.neg, by decide⟩
  have ⟨hD0, hN0, hDh, hNh, hD1, hN1⟩ : desSeps M valOne sep 0 = {sep} ∧ ndesSeps M valOne sep 0 =
      {Term.var ()} ∧ desSeps M valOne sep 1 = ∅ ∧ ndesSeps M valOne sep 1 = {Term.var (), sep} ∧
      desSeps M valOne sep 2 = {Term.var ()} ∧ ndesSeps M valOne sep 2 = ∅ :=
    have ⟨a, b, c, d, e, f⟩ := lukAndGodelDisc_tables.1
    ⟨valZero_eq ▸ a, valZero_eq ▸ b, valHalf_eq ▸ c, valHalf_eq ▸ d, valOne_eq ▸ e, valOne_eq ▸ f⟩
  have harg (S : Set ((logicLanguage .lukNegFrag).Term Unit)) : (⋃ i : Fin 1, (·.applyUnary
      (Term.var (vars i.1))) '' S) = (·.applyUnary vp) '' S := by
    ext; simp only [Set.mem_iUnion, Fin.exists_fin_one]; rfl
  have hrw : Term.func (L := logicLanguage .lukNegFrag) (l := 1) cNeg (fun i : Fin 1 ↦ Term.var
      (vars i.1)) = neg vp ∧ sep.applyUnary vp = neg vp ∧ sep.applyUnary (neg vp) = neg (neg vp) :=
    ⟨congrArg (Term.func cNeg) (funext fun i ↦ by fin_cases i; rfl),
      by rw [Term.applyUnary_def, subst_mkUnaryTerm, Term.subst],
      by rw [Term.applyUnary_def, subst_mkUnaryTerm, Term.subst]⟩
  have hp {a θ} : monadicRulePos M valOne sep vars cNeg (fun _ ↦ a) θ = ⟨(·.applyUnary vp) ''
      desSeps M valOne sep a, insert (θ.applyUnary (neg vp)) ((·.applyUnary vp) '' ndesSeps M
      valOne sep a)⟩ := congrArg₂ _ (harg _) (congrArg₂ insert (congrArg _ hrw.1) (harg _))
  have hn {a θ} : monadicRuleNeg M valOne sep vars cNeg (fun _ ↦ a) θ = ⟨insert (θ.applyUnary
      (neg vp)) ((·.applyUnary vp) '' desSeps M valOne sep a), (·.applyUnary vp) '' ndesSeps M
      valOne sep a⟩ := congrArg₂ _ (congrArg₂ insert (congrArg _ hrw.1) (harg _)) (harg _)
  have ⟨e1, e2, e3, e4, e5⟩ : monadicRulePos M valOne sep vars cNeg (fun _ ↦ 2) sep = r_t_negp ∧
      monadicRuleNeg M valOne sep vars cNeg (fun _ ↦ 2) (.var ()) = r_t_p ∧
      monadicRuleNeg M valOne sep vars cNeg (fun _ ↦ 1) (.var ()) = r_u_p ∧
      monadicRuleNeg M valOne sep vars cNeg (fun _ ↦ 1) sep = r_u_negp ∧
      monadicRulePos M valOne sep vars cNeg (fun _ ↦ 0) (.var ()) = r_f_p :=
    ⟨by rw [hp, hD1, hN1]; simp [hrw, r_t_negp], by rw [hn, hD1, hN1]; simp [r_t_p],
      by rw [hn, hDh, hNh]; simp [hrw, r_u_p], by rw [hn, hDh, hNh]; simp [hrw, r_u_negp],
      by rw [hp, hD0, hN0]; simp [hrw, r_f_p]⟩
  have hRgen : Rgen.schemas = {r_t_negp, r_t_p, r_u_p, r_u_negp, r_f_p} := by
    have h1 (x : Fin 1 → Fin 3) : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
    have hkc : ∀ kc : Σ k, (logicLanguage .lukNegFrag).Functions k, kc = ⟨1, cNeg⟩ := by
      rintro ⟨_ | _ | _ | _, ⟨_ | _, s⟩⟩ <;> first | rfl | exact (Bool.false_ne_true s).elim
    ext r; rw [mem_monadicThreeValCalculus_schemas_iff]; refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩
    · rcases hr with ⟨kc, x, y, hy, rfl⟩ | ⟨kc, x, y, hy, rfl⟩ <;> obtain rfl := hkc kc <;>
        (rw [h1 x, funMap_unary] at hy; rw [h1 x]; generalize x 0 = a at hy ⊢; fin_cases a)
      · rcases hD1 ▸ hy with rfl; exact Or.inr (Or.inr (Or.inr (Or.inr e5)))
      · exact (hDh ▸ hy).elim
      · rcases hD0 ▸ hy with rfl; exact Or.inl e1
      · exact (hN1 ▸ hy).elim
      · rcases hNh ▸ hy with rfl | rfl
        exacts [Or.inr (Or.inr (Or.inl e3)), Or.inr (Or.inr (Or.inr (Or.inl e4)))]
      · rcases hN0 ▸ hy with rfl; exact Or.inr (Or.inl e2)
    · rcases hr with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl ⟨⟨1, cNeg⟩, fun _ ↦ 2, sep, hD0 ▸ rfl, e1.symm⟩,
        Or.inr ⟨⟨1, cNeg⟩, fun _ ↦ 2, .var (), hN0 ▸ rfl, e2.symm⟩,
        Or.inr ⟨⟨1, cNeg⟩, fun _ ↦ 1, .var (), hNh ▸ Or.inl rfl, e3.symm⟩,
        Or.inr ⟨⟨1, cNeg⟩, fun _ ↦ 1, sep, hNh ▸ Or.inr rfl, e4.symm⟩,
        Or.inl ⟨⟨1, cNeg⟩, fun _ ↦ 0, .var (), hD1 ▸ rfl, e5.symm⟩]
  have hrem : (removeOverlap Rgen).schemas = {r_t_negp, r_t_p, r_u_negp} := by
    ext r; change (r ∈ Rgen.schemas ∧ r.premises ∩ r.conclusions = ∅) ↔ _; rw [hRgen]
    refine ⟨fun ⟨hr, he⟩ ↦ ?_, fun hr ↦ ?_⟩
    · have hne {a} (ha : a ∈ r.premises) (hc : a ∈ r.conclusions) :=
        Set.eq_empty_iff_forall_notMem.mp he a ⟨ha, hc⟩
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [Set.mem_insert_iff,
        Set.mem_singleton_iff, true_or, or_true]
      exacts [(hne rfl (.inr rfl)).elim, (hne rfl (.inl rfl)).elim]
    · rcases hr with rfl | rfl | rfl <;> refine ⟨by simp, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
      · rintro _ ⟨rfl, h⟩; exact nomatch Set.mem_singleton_iff.mp h
      · exact fun _ ⟨_, h⟩ ↦ h
      · rintro _ ⟨rfl, h1 | h2⟩; · exact nomatch h1
        · exact nomatch congrFun (eq_of_heq (Term.func.inj (Set.mem_singleton_iff.mp h2)).2.2) 0
  have hrep : (removeOverlap Rgen).replace r_u_negp ⟨{neg (neg vp)}, {vp}⟩ =
      lukNegStreamlinedCalculus p₀ := by
    have hrp : r_t_p = ⟨{vp, neg vp}, ∅⟩ := congrArg (SetSetRule.mk · ∅) (Set.pair_comm _ _)
    ext r; rw [SetSetCalculus.schemas_replace, hrem, schemas_lukNegStreamlinedCalculus]
    dsimp only; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]; rw [← hrp]
    refine ⟨by rintro (rfl | ⟨rfl | rfl | rfl, _⟩) <;> tauto, ?_⟩
    rintro (rfl | rfl | rfl)
    · exact Or.inr ⟨Or.inl rfl, fun h ↦ nomatch (h ▸ rfl : vp ∈ r_u_negp.premises)⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr (Or.inl rfl), fun h ↦ nomatch (h ▸ Or.inl rfl : vp ∈ r_t_p.conclusions)⟩
  have hder : SetSetProvable (removeOverlap Rgen) {neg (neg vp)} {vp} :=
    setSetProvable_step (hrem ▸ by simp : r_u_negp ∈ (removeOverlap Rgen).schemas) Term.var
      (fun _ h ↦ by rwa [Term.subst_var]) fun δ hδ ↦ by
      rw [Term.subst_var]; rcases hδ with rfl | hδ'
      · exact SetSetProvable.overlap ⟨vp, Or.inl rfl, rfl⟩
      · rw [Set.mem_singleton_iff.mp hδ', setSetProvable_iff]
        refine ⟨SetSetDerivIn.discont r_t_p (fun _ ↦ neg vp) (hrem ▸ by simp) ?_ rfl⟩
        rintro _ (rfl | h); · simp only [vp, neg, subst_mkUnaryTerm, Term.subst]; exact Or.inr rfl
        · rw [Set.mem_singleton_iff.mp h]; exact Or.inl rfl
  have hM := monadicThreeValCalculus_complete_analytic (M := M) (d := valOne) (u₁ := valZero)
    (u₂ := valHalf) (sep := sep)
    (by rw [logicMatrix_designated, logicDesignated_lukNegFrag, desOne_def])
    fin3_univ_val (Or.inl ⟨by rw [realize_mkUnaryTerm, Term.realize_var, logicMatrix_designated,
      logicDesignated_lukNegFrag, mem_desOne_iff]; decide,
      by rw [realize_mkUnaryTerm, Term.realize_var, logicMatrix_designated,
      logicDesignated_lukNegFrag, mem_desOne_iff]; decide⟩) P
  have hS1 := streamlineS1_removeOverlap (R := Rgen) (M := M) (Θ := {Term.var (), sep})
  have hS4 := streamlineS4_replaceSubrule (R := removeOverlap Rgen) (M := M)
    (Θ := {Term.var (), sep}) (r₀ := r_u_negp) (r' := ⟨{neg (neg vp)}, {vp}⟩)
    ⟨Set.Subset.rfl, Set.singleton_subset_iff.mpr (Or.inl rfl)⟩ hder
  exact ⟨hRgen, hrep, (hrep ▸ hS4.1).trans (hS1.1 Set.univ),
    hrep ▸ hS4.2.1 (hS1.2.2.1 hM.2.2.1), hrep ▸ hS4.2.2 (hS1.2.2.2 hM.2.2.2.1)⟩
end LukNegExample

section StreamlinedMonadicExamples
variable {P : Type w}
/-- Streamlined 23-rule $\textsc{Set-Set}$ calculus for Łukasiewicz logic $\mathbf{\L_3}$. -/
def lukStreamlinedSetSetCalculus (p q : P) : SetSetCalculus (logicLanguage .lukasiewicz) P where
  schemas := let vp := Term.var p; let vq := Term.var q
    let neg := mkUnaryTerm (tag := .lukasiewicz) (α := P) .neg (by decide)
    let imp := mkBinaryTerm (tag := .lukasiewicz) (α := P) .imp (by decide)
    lukNegRuleSet .lukasiewicz (by decide) p ∪ andOrRuleSet false .lukasiewicz (by decide) .conj
      (by decide) p q ∪ andOrRuleSet true .lukasiewicz (by decide) .disj (by decide) p q ∪
      { ⟨{neg vp}, {imp vp vq}⟩, ⟨{vq}, {imp vp vq}⟩, ⟨∅, {imp vp vq, neg vq, vp}⟩, ⟨{neg vq, vp},
        {neg (imp vp vq)}⟩, ⟨{imp vp vq, neg vq}, {neg vp}⟩, ⟨{neg (imp vp vq)}, {neg vq}⟩,
        ⟨{neg (imp vp vq)}, {vp}⟩, ⟨{vp, imp vp vq}, {vq}⟩ }
/-- Explicit rule-schema set of `lukStreamlinedSetSetCalculus p q`. -/
theorem schemas_lukStreamlinedSetSetCalculus (p q : P) :
    (lukStreamlinedSetSetCalculus p q).schemas =
    let vp := Term.var p; let vq := Term.var q
    let neg := mkUnaryTerm (tag := .lukasiewicz) (α := P) .neg (by decide)
    let conj := mkBinaryTerm (tag := .lukasiewicz) (α := P) .conj (by decide)
    let disj := mkBinaryTerm (tag := .lukasiewicz) (α := P) .disj (by decide)
    let imp := mkBinaryTerm (tag := .lukasiewicz) (α := P) .imp (by decide)
    ({ ⟨{vp}, {neg (neg vp)}⟩, ⟨{neg (neg vp)}, {vp}⟩, ⟨{vp, neg vp}, ∅⟩ } : Set _) ∪
      { ⟨{vp, vq}, {conj vp vq}⟩, ⟨{conj vp vq}, {vp}⟩, ⟨{conj vp vq}, {vq}⟩,
        ⟨{neg (conj vp vq)}, {neg vp, neg vq}⟩, ⟨{neg vp}, {neg (conj vp vq)}⟩,
        ⟨{neg vq}, {neg (conj vp vq)}⟩ } ∪
      { ⟨{vp}, {disj vp vq}⟩, ⟨{vq}, {disj vp vq}⟩, ⟨{disj vp vq}, {vp, vq}⟩,
        ⟨{neg vp, neg vq}, {neg (disj vp vq)}⟩, ⟨{neg (disj vp vq)}, {neg vp}⟩,
        ⟨{neg (disj vp vq)}, {neg vq}⟩ } ∪
      { ⟨{neg vp}, {imp vp vq}⟩, ⟨{vq}, {imp vp vq}⟩, ⟨∅, {imp vp vq, neg vq, vp}⟩,
        ⟨{neg vq, vp}, {neg (imp vp vq)}⟩, ⟨{imp vp vq, neg vq}, {neg vp}⟩,
        ⟨{neg (imp vp vq)}, {neg vq}⟩, ⟨{neg (imp vp vq)}, {vp}⟩,
        ⟨{vp, imp vp vq}, {vq}⟩ } := by rfl
/-- Finitariness, adequacy, and $\{p, \neg p\}$-analyticity of
`lukStreamlinedSetSetCalculus p q`. -/
theorem lukStreamlinedSetSetCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (lukStreamlinedSetSetCalculus p q).IsFinitary ∧ (lukStreamlinedSetSetCalculus
      p q).AdequateForMatrix (logicMatrix .lukasiewicz) ∧ (lukStreamlinedSetSetCalculus
      p q).IsThetaAnalytic {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  refine adequate_desOne_lukFrag (by decide) logicDesignated_lukasiewicz ⟨rfl, rfl, rfl, rfl, rfl⟩
    hpq
    (fun _ h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨by simp, by simp⟩)
    (fun _ h ↦ by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [LogicalMatrix.setSetRel_iff]; intro v; generalize hxp : v p = xp, hxq : v q = xq
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
         forall_eq_or_imp, forall_eq, false_implies, implies_true, exists_eq_or_imp,
         exists_eq_left, realize_mkUnaryTerm, realize_mkBinaryTerm, Term.realize_var,
         mem_desOne_iff, *]; fin_cases xp <;> fin_cases xq <;> decide))
    rfl fun {Ω T} hno hnot φ ψ hψ ↦ ?_
  have hi : _ ⊆ (lukStreamlinedSetSetCalculus p q).schemas := fun _ h ↦ Or.inr h
  simp only [lukStreamlinedSetSetCalculus, Set.insert_subset_iff, Set.singleton_subset_iff] at hi
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hi
  exact solveBin1 hno hnot hpq hψ
    [([1], [4]), ([2], [4]), ([], [4, 3, 0]), ([3, 0], [5]),
     ([4, 3], [1]), ([5], [3]), ([5], [0]), ([0, 4], [2])]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩)
    (evalBinarySym .lukasiewicz .imp) (by decide)

/-- Streamlined 21-rule $\textsc{Set-Set}$ calculus for Strong Kleene logic $\mathbf{K}$. -/
def strongKleeneStreamlinedCalculus (p q : P) :
    SetSetCalculus (logicLanguage .strongKleene) P where
  schemas := let vp := Term.var p; let vq := Term.var q
    let neg := mkUnaryTerm (tag := .strongKleene) (α := P) .neg (by decide)
    let imp := mkBinaryTerm (tag := .strongKleene) (α := P) .imp (by decide)
    lukNegRuleSet .strongKleene (by decide) p ∪ andOrRuleSet false .strongKleene (by decide) .conj
      (by decide) p q ∪ andOrRuleSet true .strongKleene (by decide) .disj (by decide) p q ∪
      { ⟨{neg vp}, {imp vp vq}⟩, ⟨{vq}, {imp vp vq}⟩, ⟨{neg vq, vp}, {neg (imp vp vq)}⟩,
        ⟨{imp vp vq}, {neg vp, vq}⟩, ⟨{neg (imp vp vq)}, {neg vq}⟩, ⟨{neg (imp vp vq)}, {vp}⟩ }
/-- Explicit rule-schema set of `strongKleeneStreamlinedCalculus p q`. -/
theorem schemas_strongKleeneStreamlinedCalculus (p q : P) :
    (strongKleeneStreamlinedCalculus p q).schemas =
    let vp := Term.var p; let vq := Term.var q
    let neg := mkUnaryTerm (tag := .strongKleene) (α := P) .neg (by decide)
    let conj := mkBinaryTerm (tag := .strongKleene) (α := P) .conj (by decide)
    let disj := mkBinaryTerm (tag := .strongKleene) (α := P) .disj (by decide)
    let imp := mkBinaryTerm (tag := .strongKleene) (α := P) .imp (by decide)
    ({ ⟨{vp}, {neg (neg vp)}⟩, ⟨{neg (neg vp)}, {vp}⟩, ⟨{vp, neg vp}, ∅⟩ } : Set _) ∪
      { ⟨{vp, vq}, {conj vp vq}⟩, ⟨{conj vp vq}, {vp}⟩, ⟨{conj vp vq}, {vq}⟩,
        ⟨{neg (conj vp vq)}, {neg vp, neg vq}⟩, ⟨{neg vp}, {neg (conj vp vq)}⟩,
        ⟨{neg vq}, {neg (conj vp vq)}⟩ } ∪
      { ⟨{vp}, {disj vp vq}⟩, ⟨{vq}, {disj vp vq}⟩, ⟨{disj vp vq}, {vp, vq}⟩,
        ⟨{neg vp, neg vq}, {neg (disj vp vq)}⟩, ⟨{neg (disj vp vq)}, {neg vp}⟩,
        ⟨{neg (disj vp vq)}, {neg vq}⟩ } ∪
      { ⟨{neg vp}, {imp vp vq}⟩, ⟨{vq}, {imp vp vq}⟩, ⟨{neg vq, vp}, {neg (imp vp vq)}⟩,
        ⟨{imp vp vq}, {neg vp, vq}⟩, ⟨{neg (imp vp vq)}, {neg vq}⟩,
        ⟨{neg (imp vp vq)}, {vp}⟩ } := by rfl
/-- Finitariness, adequacy, and $\{p, \neg p\}$-analyticity of
`strongKleeneStreamlinedCalculus p q`. -/
theorem strongKleeneStreamlinedCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (strongKleeneStreamlinedCalculus p q).IsFinitary ∧ (strongKleeneStreamlinedCalculus
      p q).AdequateForMatrix (logicMatrix .strongKleene) ∧ (strongKleeneStreamlinedCalculus
      p q).IsThetaAnalytic {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  refine adequate_desOne_lukFrag (by decide) logicDesignated_strongKleene
    ⟨rfl, rfl, rfl, rfl, rfl⟩ hpq
    (fun _ h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩)
    (fun _ h ↦ by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (rw [LogicalMatrix.setSetRel_iff]; intro v; generalize hxp : v p = xp, hxq : v q = xq
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
         exists_eq_or_imp, exists_eq_left, realize_mkUnaryTerm, realize_mkBinaryTerm,
         Term.realize_var, mem_desOne_iff, *]; fin_cases xp <;> fin_cases xq <;> decide)) rfl
    fun {Ω T} hno hnot φ ψ hψ ↦ ?_
  have hi : _ ⊆ (strongKleeneStreamlinedCalculus p q).schemas := fun _ h ↦ Or.inr h
  simp only [strongKleeneStreamlinedCalculus, Set.insert_subset_iff,
    Set.singleton_subset_iff] at hi; obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hi
  exact solveBin1 hno hnot hpq hψ
    [([1], [4]), ([2], [4]), ([3, 0], [5]), ([4], [1, 2]), ([5], [3]), ([5], [0])]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨r1, r2, r3, r4, r5, r6⟩)
    (evalBinarySym .strongKleene .imp) (by decide)

/-- Self-implication $p \to p$ separates `0` and `1` in `logicMatrix .kleeImpFrag`, witnessing
monadicity. -/
theorem kleeImpSelfSep_isSeparator :
    let sep := mkBinaryTerm (tag := .kleeImpFrag) .imp (by decide) (Term.var ()) (Term.var ())
    (logicMatrix .kleeImpFrag).IsSeparator sep valZero valHalf ∧
      (logicMatrix .kleeImpFrag).Separates {Term.var (), sep} ∧
      (logicMatrix .kleeImpFrag).IsMonadic :=
  monadic_of_sep_desOne (logicMatrix_designated _ ▸ logicDesignated_kleeImpFrag)
    (Or.inl ⟨by rw [realize_mkBinaryTerm, Term.realize_var, logicMatrix_designated,
        logicDesignated_kleeImpFrag, mem_desOne_iff]; decide,
      by rw [realize_mkBinaryTerm, Term.realize_var, logicMatrix_designated,
        logicDesignated_kleeImpFrag, mem_desOne_iff]; decide⟩)
/-- Streamlined 7-rule $\textsc{Set-Set}$ calculus for `logicMatrix .kleeImpFrag` using separator
$p \to p$ (`MultipleConclusionCalculi.tex`, lines 1292–1303). -/
def kleeImpSelfSepCalculus (p q : P) : SetSetCalculus (logicLanguage .kleeImpFrag) P where
  schemas := let vp := Term.var p; let vq := Term.var q
    let imp := mkBinaryTerm (tag := .kleeImpFrag) (α := P) .imp (by decide)
    { ⟨{imp vq vq, vp}, {imp (imp vp vq) (imp vp vq)}⟩, ⟨{imp vp vq}, {imp vp vp, vq}⟩,
      ⟨{vq}, {imp vp vq}⟩, ⟨{imp (imp vp vq) (imp vp vq)}, {imp vp vq, imp vq vq}⟩,
      ⟨{imp (imp vp vq) (imp vp vq)}, {imp vp vq, vp}⟩, ⟨{imp vp vp}, {imp vp vq, vp}⟩,
      ⟨{imp vp vq, vp}, {vq}⟩ }
/-- Explicit rule-schema set of `kleeImpSelfSepCalculus p q`. -/
theorem schemas_kleeImpSelfSepCalculus (p q : P) :
    (kleeImpSelfSepCalculus p q).schemas =
    let vp := Term.var p; let vq := Term.var q
    let imp := mkBinaryTerm (tag := .kleeImpFrag) (α := P) .imp (by decide)
    { ⟨{imp vq vq, vp}, {imp (imp vp vq) (imp vp vq)}⟩, ⟨{imp vp vq}, {imp vp vp, vq}⟩,
      ⟨{vq}, {imp vp vq}⟩, ⟨{imp (imp vp vq) (imp vp vq)}, {imp vp vq, imp vq vq}⟩,
      ⟨{imp (imp vp vq) (imp vp vq)}, {imp vp vq, vp}⟩, ⟨{imp vp vp}, {imp vp vq, vp}⟩,
      ⟨{imp vp vq, vp}, {vq}⟩ } := by rfl
/-- Finitariness, adequacy, and $\{p, p \to p\}$-analyticity of `kleeImpSelfSepCalculus p q`. -/
theorem kleeImpSelfSepCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (kleeImpSelfSepCalculus p q).IsFinitary ∧ (kleeImpSelfSepCalculus p q).AdequateForMatrix
      (logicMatrix .kleeImpFrag) ∧ (kleeImpSelfSepCalculus p q).IsThetaAnalytic
      {Term.var (), mkBinaryTerm .imp (by decide) (Term.var ()) (Term.var ())} := by
  let imp := mkBinaryTerm (tag := .kleeImpFrag) (α := P) .imp (by decide)
  let selfT (χ : (logicLanguage .kleeImpFrag).Term P) := imp χ χ
  have hfin : (kleeImpSelfSepCalculus p q).IsFinitary := by
    rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨by simp, by simp⟩
  have hsub : (kleeImpSelfSepCalculus p q).schemas ⊆ (kleeImpSelfSepCalculus p q).schemas :=
    Set.Subset.rfl
  simp only [kleeImpSelfSepCalculus, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7⟩ := hsub
  let sep : (logicLanguage .kleeImpFrag).Term Unit :=
    mkBinaryTerm .imp (by decide) (Term.var ()) (Term.var ())
  have hmemS {Ω} {χ : (logicLanguage .kleeImpFrag).Term P} (hχ : χ ∈ Term.setSubtermClosure Ω) :
      χ ∈ Term.sepSubtermClosure {Term.var (), sep} Ω ∧
      selfT χ ∈ Term.sepSubtermClosure {Term.var (), sep} Ω := by
    have h := sep_mem_S (sep := sep) hχ
    rwa [Term.applyUnary_def, subst_mkBinaryTerm, Term.subst] at h
  refine ⟨hfin, adequate_analytic_of_val (fun T ↦ valD false T selfT) (fun _ _ ↦ by
    rw [logicMatrix_designated, logicDesignated_kleeImpFrag, valD_mem_desOne]) hfin
    (by
      rintro r (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      (rw [logicMatrix_def, logicDesignated_kleeImpFrag, LogicalMatrix.setSetRel_iff]
       intro v; generalize hxp : v p = xp, hxq : v q = xq
       simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
         exists_eq_or_imp, exists_eq_left, realize_mkBinaryTerm, Term.realize_var,
         mem_desOne_iff, *]; fin_cases xp <;> fin_cases xq <;> decide))
    fun Ω T hnot {k} c ts hc ↦ ?_⟩
  match k, c with
  | 0, e | _ + 3, e => nomatch e
  | 1, ⟨s, hs⟩ => cases s <;> exact (Bool.false_ne_true hs).elim
  | 2, ⟨s, hs⟩ => cases s with
    | conj | disj | bullet => exact (Bool.false_ne_true hs).elim
    | imp =>
      classical
      have s0 := hmemS (mem_arg (i := 0) hc); have s1 := hmemS (mem_arg (i := 1) hc)
      rw [show Term.func (L := logicLanguage .kleeImpFrag) (l := 2) ⟨.imp, hs⟩ ts =
        imp (ts 0) (ts 1) from congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)] at hc ⊢
      have si := hmemS hc; obtain ⟨σ, hp, hq⟩ := exists_binSub hpq (ts 0) (ts 1)
      change _ = kleeImp (valD false T selfT (ts 0)) (valD false T selfT (ts 1))
      refine valD_eq ?_ fun ⟨hniT, _⟩ ↦ ?_
      · rw [show imp (ts 0) (ts 1) ∈ T ↔ (ts 0 ∉ T ∧ selfT (ts 0) ∈ T) ∨ ts 1 ∈ T from
          ⟨fun hi ↦ (f12 hnot hr2 σ hi s0.2 s1.1).elim (fun hs0 ↦ if ht0 : ts 0 ∈ T then Or.inr
            (f21 hnot hr7 σ hi ht0 s1.1) else Or.inl ⟨ht0, hs0⟩) Or.inr, fun
            | Or.inl ⟨ht0, hs0⟩ => (f12 hnot hr6 σ hs0 si.1 s0.1).resolve_right ht0
            | Or.inr ht1 => f11 hnot hr3 σ ht1 si.1⟩,
          (valD1_raw (neg := selfT) (ts 0)).2, (valD1_raw (neg := selfT) (ts 1)).1]
        generalize valD false T selfT (ts 0) = x, valD false T selfT (ts 1) = y
        fin_cases x <;> fin_cases y <;> decide
      · rw [show selfT (imp (ts 0) (ts 1)) ∈ T ↔ ts 0 ∈ T ∧ (ts 1 ∉ T ∧ selfT (ts 1) ∈ T)
          from ⟨fun hsi ↦ ⟨(f12 hnot hr5 σ hsi si.1 s0.1).resolve_left hniT, fun ht1 ↦ hniT
            (f11 hnot hr3 σ ht1 si.1), (f12 hnot hr4 σ hsi si.1 s1.2).resolve_left hniT⟩,
            fun ⟨ht0, _, hs1⟩ ↦ f21 hnot hr1 σ hs1 ht0 si.2⟩,
          (valD1_raw (neg := selfT) (ts 0)).1, (valD1_raw (neg := selfT) (ts 1)).2]
        generalize valD false T selfT (ts 0) = x, valD false T selfT (ts 1) = y
        fin_cases x <;> fin_cases y <;> decide

/-- Streamlined 2-rule $\textsc{Set-Set}$ calculus for Gödel negation $\neg_{\mathbf{G3}}$. -/
def godelNegStreamlinedCalculus (p : P) : SetSetCalculus (logicLanguage .godelNegFrag) P where
  schemas := let vp := Term.var p
    let neg := mkUnaryTerm (tag := .godelNegFrag) (α := P) .neg (by decide)
    { ⟨{vp, neg vp}, ∅⟩, ⟨∅, {neg vp, neg (neg vp)}⟩ }
/-- Explicit rule-schema set of `godelNegStreamlinedCalculus p`. -/
theorem schemas_godelNegStreamlinedCalculus (p : P) :
    (godelNegStreamlinedCalculus p).schemas =
    let vp := Term.var p
    let neg := mkUnaryTerm (tag := .godelNegFrag) (α := P) .neg (by decide)
    { ⟨{vp, neg vp}, ∅⟩, ⟨∅, {neg vp, neg (neg vp)}⟩ } := by rfl
/-- Finitariness, adequacy, and $\{p, \neg p\}$-analyticity of `godelNegStreamlinedCalculus p`. -/
theorem godelNegStreamlinedCalculus_adequate_and_analytic (p : P) :
    (godelNegStreamlinedCalculus p).IsFinitary ∧ (godelNegStreamlinedCalculus p).AdequateForMatrix
      (logicMatrix .godelNegFrag) ∧ (godelNegStreamlinedCalculus p).IsThetaAnalytic
      {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  let neg := mkUnaryTerm (tag := .godelNegFrag) (α := P) .neg (by decide)
  have hfin : (godelNegStreamlinedCalculus p).IsFinitary := by
    rintro _ (rfl | rfl) <;> exact ⟨by simp, by simp⟩
  refine ⟨hfin, adequate_analytic_tag (fun T ↦ valD false T neg) (fun _ _ ↦ by
      rw [logicMatrix_designated, logicDesignated_godelNegFrag, valD_mem_desOne]) hfin
    (fun r hr ↦ by
      rw [logicMatrix_def, logicDesignated_godelNegFrag, LogicalMatrix.setSetRel_iff]
      intro v; generalize hxp : v p = xp
      rcases hr with rfl | rfl <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          forall_eq_or_imp, forall_eq, false_and, false_implies, implies_true, exists_eq_or_imp,
          exists_eq_left, realize_mkUnaryTerm, Term.realize_var, mem_desOne_iff, *]
      exacts [fun h ↦ by exfalso; revert h; fin_cases xp <;> decide,
        by fin_cases xp <;> decide]) rfl rfl
    (fun {Ω T} hnot φ hψ ↦ by
      have hSn := neg_mem_S (hN := by decide) hψ
      obtain ⟨_, hc0⟩ := valD1_iff (T := T) (neg := neg) (tag_no (Or.inl rfl) hnot φ (mem_un hψ))
      refine valD_eq (by rw [hc0]; generalize valD false T neg φ = x; fin_cases x <;> decide)
        fun _ ↦ by
          rw [show neg (mkUnaryTerm .neg (by decide) φ) ∈ T ↔ neg φ ∉ T from
            ⟨fun hnn hn ↦ f20 hnot (Or.inl rfl) (fun _ ↦ neg φ) hn hnn, fun hn ↦ (f02 hnot
              (Or.inr rfl) (fun _ ↦ φ) hSn.1 hSn.2).resolve_left hn⟩, hc0]
          generalize valD false T neg φ = x; fin_cases x <;> decide)
    (fun _ s hs _ _ _ ↦ by cases s <;> exact (Bool.false_ne_true hs).elim)⟩

/-- Streamlined 15-rule $\textsc{Set-Set}$ calculus for `(logicMatrix .lp).compl` (`D = {0}`). -/
def lpComplStreamlinedCalculus (p q : P) : SetSetCalculus (logicLanguage .lp) P where
  schemas := lukNegRuleSet .lp (by decide) p ∪ andOrRuleSet true .lp (by decide) .conj (by decide)
    p q ∪ andOrRuleSet false .lp (by decide) .disj (by decide) p q
/-- Explicit rule-schema set of `lpComplStreamlinedCalculus p q`. -/
theorem schemas_lpComplStreamlinedCalculus (p q : P) :
    (lpComplStreamlinedCalculus p q).schemas =
    let vp := Term.var p; let vq := Term.var q
    let neg := mkUnaryTerm (tag := .lp) (α := P) .neg (by decide)
    let conj := mkBinaryTerm (tag := .lp) (α := P) .conj (by decide)
    let disj := mkBinaryTerm (tag := .lp) (α := P) .disj (by decide)
    ({ ⟨{vp}, {neg (neg vp)}⟩, ⟨{neg (neg vp)}, {vp}⟩, ⟨{vp, neg vp}, ∅⟩ } : Set _) ∪
      { ⟨{vp}, {conj vp vq}⟩, ⟨{vq}, {conj vp vq}⟩, ⟨{conj vp vq}, {vp, vq}⟩,
        ⟨{neg vp, neg vq}, {neg (conj vp vq)}⟩, ⟨{neg (conj vp vq)}, {neg vp}⟩,
        ⟨{neg (conj vp vq)}, {neg vq}⟩ } ∪
      { ⟨{vp, vq}, {disj vp vq}⟩, ⟨{disj vp vq}, {vp}⟩, ⟨{disj vp vq}, {vq}⟩,
        ⟨{neg (disj vp vq)}, {neg vp, neg vq}⟩, ⟨{neg vp}, {neg (disj vp vq)}⟩,
        ⟨{neg vq}, {neg (disj vp vq)}⟩ } := by rfl
/-- Streamlined upside-down $\textsc{Set-Set}$ calculus for the Logic of Paradox $\mathbf{LP}$. -/
def lpStreamlinedCalculus (p q : P) : SetSetCalculus (logicLanguage .lp) P :=
  (lpComplStreamlinedCalculus p q).flip
/-- Definitional equality for `lpStreamlinedCalculus`. -/
theorem lpStreamlinedCalculus_def (p q : P) :
    lpStreamlinedCalculus p q = (lpComplStreamlinedCalculus p q).flip := by rfl
/-- Finitariness, adequacy, and $\{p, \neg p\}$-analyticity of `lpStreamlinedCalculus p q`. -/
theorem lpStreamlinedCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (lpStreamlinedCalculus p q).IsFinitary ∧ (lpStreamlinedCalculus p q).AdequateForMatrix
      (logicMatrix .lp) ∧ (lpStreamlinedCalculus p q).IsThetaAnalytic
      {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  let Rc := lpComplStreamlinedCalculus p q; let neg := mkUnaryTerm (tag := .lp) (α := P) .neg
    (by decide)
  have hfinC : Rc.IsFinitary := fun r hr ↦ by
    rcases hr with ((h | h) | h)
    exacts [lukNegRuleSet_fin r h, andOrRuleSet_fin r h, andOrRuleSet_fin r h]
  have hD : (logicMatrix .lp).compl.designated = ({valZero} : Set (Fin 3)) := by
    ext x; simp only [LogicalMatrix.compl_designated, logicMatrix_designated, logicDesignated_lp,
      Set.mem_compl_iff, notMem_desTwo_iff, Set.mem_singleton_iff]
  have hsubN : lukNegRuleSet .lp (by decide) p ⊆ Rc.schemas := fun _ h ↦ Or.inl (Or.inl h)
  have hC : Rc.AdequateForMatrix (logicMatrix .lp).compl ∧
      Rc.IsThetaAnalytic {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
    refine adequate_analytic_tag (M := (logicMatrix .lp).compl) (fun T χ ↦ lukNeg (valD false T
      neg χ)) (fun T χ ↦ by
        rw [hD, Set.mem_singleton_iff, ← valD_mem_desOne (T := T) (neg := neg) (χ := χ),
          mem_desOne_iff]
        generalize valD false T neg χ = x; fin_cases x <;> decide)
      hfinC (fun r hr ↦ by
      change LogicalMatrix.setSetRel ⟨(logicMatrix .lp).compl.designated⟩ P _ _; rw [hD]
      rcases hr with ((hr | hr) | hr)
      · exact lukNegRuleSet_sound
          (fun x ↦ by simp only [Set.mem_singleton_iff]; fin_cases x <;> decide) hr
      · exact andOrRuleSet_sound
          (fun x y ↦ by simp only [Set.mem_singleton_iff]; fin_cases x <;> fin_cases y <;>
            decide) hr
      · exact andOrRuleSet_sound
          (fun x y ↦ by simp only [Set.mem_singleton_iff]; fin_cases x <;> fin_cases y <;>
            decide) hr)
      rfl rfl (fun hnot _ hψ ↦ by
        rw [step_lukNeg_des (hsubN (Or.inl rfl)) (hsubN (Or.inr (Or.inl rfl)))
          (hsubN (Or.inr (Or.inr rfl))) rfl rfl rfl hnot hψ]
        generalize valD false _ neg _ = x; fin_cases x <;> decide)
      fun {Ω T} hnot s hs φ ψ hψ ↦ ?_
    have hno := tag_no (hsubN (Or.inr (Or.inr rfl))) hnot
    cases s with
    | imp | bullet => exact (Bool.false_ne_true hs).elim
    | conj =>
      rw [step_andOr (isOr := true) hpq (fun _ h ↦ Or.inl (Or.inr h)) hno hnot hψ]
      generalize valD false T neg φ = x, valD false T neg ψ = y
      fin_cases x <;> fin_cases y <;> decide
    | disj =>
      rw [step_andOr (isOr := false) (R := Rc) hpq (fun _ h ↦ Or.inr h) hno hnot hψ]
      generalize valD false T neg φ = x, valD false T neg ψ = y
      fin_cases x <;> fin_cases y <;> decide
  have hdual := filterComplementation_upsideDown_duality (logicMatrix .lp).compl hfinC
  have hadq := hdual.2.2.1.mpr hC.1; rw [(logicMatrix .lp).compl_compl] at hadq
  exact ⟨(SetSetCalculus.flip_isFinitary_iff Rc).mpr hfinC, hadq, (hdual.2.2.2 _).mpr hC.2⟩

/-- Streamlined 15-rule calculus for Post's three-valued logic $\mathbf{P_3}$. -/
def postStreamlinedCalculus (p q : P) : SetSetCalculus (logicLanguage .post) P where
  schemas := let vp := Term.var p; let neg := mkUnaryTerm (tag := .post) (α := P) .neg (by decide)
    andOrRuleSet false .post (by decide) .conj (by decide) p q ∪ andOrRuleSet true .post
      (by decide) .disj (by decide) p q ∪
      { ⟨∅, {neg (neg vp), neg vp, vp}⟩, ⟨{neg (neg vp), vp}, ∅⟩, ⟨{neg vp, vp}, ∅⟩ }
/-- Explicit rule-schema set of `postStreamlinedCalculus p q`. -/
theorem schemas_postStreamlinedCalculus (p q : P) :
    (postStreamlinedCalculus p q).schemas =
    let vp := Term.var p; let vq := Term.var q
    let neg := mkUnaryTerm (tag := .post) (α := P) .neg (by decide)
    let conj := mkBinaryTerm (tag := .post) (α := P) .conj (by decide)
    let disj := mkBinaryTerm (tag := .post) (α := P) .disj (by decide)
    ({ ⟨{vp, vq}, {conj vp vq}⟩, ⟨{conj vp vq}, {vp}⟩, ⟨{conj vp vq}, {vq}⟩,
        ⟨{neg (conj vp vq)}, {neg vp, neg vq}⟩, ⟨{neg vp}, {neg (conj vp vq)}⟩,
        ⟨{neg vq}, {neg (conj vp vq)}⟩ } : Set _) ∪
      { ⟨{vp}, {disj vp vq}⟩, ⟨{vq}, {disj vp vq}⟩, ⟨{disj vp vq}, {vp, vq}⟩,
        ⟨{neg vp, neg vq}, {neg (disj vp vq)}⟩, ⟨{neg (disj vp vq)}, {neg vp}⟩,
        ⟨{neg (disj vp vq)}, {neg vq}⟩ } ∪
      { ⟨∅, {neg (neg vp), neg vp, vp}⟩, ⟨{neg (neg vp), vp}, ∅⟩,
        ⟨{neg vp, vp}, ∅⟩ } := by rfl
/-- Finitariness, adequacy, and $\{p, \neg p\}$-analyticity of `postStreamlinedCalculus p q`. -/
theorem postStreamlinedCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (postStreamlinedCalculus p q).IsFinitary ∧ (postStreamlinedCalculus p q).AdequateForMatrix
      (logicMatrix .post) ∧ (postStreamlinedCalculus p q).IsThetaAnalytic
      {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  let neg := mkUnaryTerm (tag := .post) (α := P) .neg (by decide)
  have hfin : (postStreamlinedCalculus p q).IsFinitary := fun r hr ↦ by
    rcases hr with ((h | h) | h)
    exacts [andOrRuleSet_fin r h, andOrRuleSet_fin r h,
      by rcases h with rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩]
  refine ⟨hfin, adequate_analytic_tag (fun T ↦ valD false T neg) (fun _ _ ↦ by
      rw [logicMatrix_designated, logicDesignated_post, valD_mem_desOne]) hfin (fun r hr ↦ by
      rw [logicMatrix_def, logicDesignated_post]; rcases hr with (hr | hr) | hr
      · exact andOrRuleSet_sound
          (fun x y ↦ by simp only [mem_desOne_iff]; fin_cases x <;> fin_cases y <;> decide) hr
      · exact andOrRuleSet_sound
          (fun x y ↦ by simp only [mem_desOne_iff]; fin_cases x <;> fin_cases y <;> decide) hr
      · rw [LogicalMatrix.setSetRel_iff]; intro v; generalize hxp : v p = xp
        rcases hr with rfl | rfl | rfl <;>
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
            forall_eq_or_imp, forall_eq, false_and, false_implies, implies_true, exists_eq_or_imp,
            exists_eq_left, realize_mkUnaryTerm, Term.realize_var, mem_desOne_iff, *]
        · fin_cases xp <;> decide
        exacts [fun h ↦ by exfalso; revert h; fin_cases xp <;> decide,
          fun h ↦ by exfalso; revert h; fin_cases xp <;> decide])
    rfl rfl (fun {Ω T} hnot φ hψ ↦ by
      have hS0 := neg_mem_S (hN := by decide) (mem_un hψ)
      have hSn := neg_mem_S (hN := by decide) hψ
      obtain ⟨hc2, hc0⟩ := valD1_iff (T := T) (neg := neg)
        (tag_no' (Or.inr (Or.inr (Or.inr rfl))) hnot φ (mem_un hψ))
      refine valD_eq (by rw [hc0]; generalize valD false T neg φ = x; fin_cases x <;> decide)
        fun ⟨hφT, hy2⟩ ↦ by
        rw [show neg (mkUnaryTerm .neg (by decide) φ) ∈ T ↔ φ ∉ T ∧ neg φ ∉ T from
          ⟨fun hnn ↦ ⟨fun ht0 ↦ f20 hnot (Or.inr (Or.inr (Or.inl rfl))) (fun _ ↦ φ) hnn ht0,
              fun hnt0 ↦ f20 hnot (Or.inr (Or.inr (Or.inr rfl))) (fun _ ↦ neg φ) hnn hnt0⟩,
           fun ⟨ht0, hnt0⟩ ↦ by
             obtain ⟨_, rfl | rfl | rfl, h⟩ := fRule hnot (Or.inr (Or.inl rfl)) (fun _ ↦ φ)
               (by simp) fun _ h ↦ by
                 rcases h with rfl | rfl | rfl <;>
                   simp +zetaDelta only [Term.subst, subst_mkUnaryTerm, *]
             all_goals simp only [Term.subst, subst_mkUnaryTerm] at h
             exacts [h, (hnt0 h).elim, (ht0 h).elim]⟩, hc2, hc0]
        clear hφT hy2; generalize valD false T neg φ = x; fin_cases x <;> decide)
    (fun {Ω T} hnot s hs φ ψ hψ ↦ by
      have hno := tag_no' (Or.inr (Or.inr (Or.inr rfl))) hnot
      cases s with
      | conj => rw [step_andOr (isOr := false) hpq (fun _ h ↦ Or.inl (Or.inl h)) hno hnot hψ]; rfl
      | disj => rw [step_andOr (isOr := true) hpq (fun _ h ↦ Or.inl (Or.inr h)) hno hnot hψ]; rfl
      | imp | bullet => exact (Bool.false_ne_true hs).elim)⟩
end StreamlinedMonadicExamples

section ConcreteAndL7
variable {P : Type w}
/-- Adequacy and $\{p, \neg p\}$-analyticity of Sobociński's `s3ImpNegCalculus p q`
(`MultipleConclusionCalculi.tex`, lines 55–82). -/
theorem s3ImpNegCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (s3ImpNegCalculus p q).AdequateForMatrix (logicMatrix .sobocinski) ∧
      (s3ImpNegCalculus p q).IsThetaAnalytic
        {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  have hsub := (schemas_s3ImpNegCalculus p q).symm.subset
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
  obtain ⟨hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9⟩ := hsub
  refine adequate_analytic_tag (fun T ↦ valD true T (mkUnaryTerm .neg (by decide)))
    (fun _ _ ↦ by rw [logicMatrix_designated, logicDesignated_sobocinski, valD_mem_desTwo])
    (s3ImpNegCalculus_isFinitary p q) (s3ImpNegCalculus_soundForMatrix p q) rfl rfl
    (fun hnot _ hψ ↦ step_lukNeg_des hr1 hr2 hr3 rfl rfl rfl hnot hψ)
    fun {Ω T} hnot s hs φ ψ hψ ↦ ?_
  cases s with
  | conj | disj | bullet => exact (Bool.false_ne_true hs).elim
  | imp =>
    exact solveBin2 hr3 hnot hpq hψ
      [([1, 2], [4]), ([0, 3], [5]), ([4, 3], [1]), ([5], [0]), ([5], [3]), ([0, 4], [2])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hr4, hr5, hr6, hr7, hr8, hr9⟩)
      (evalBinarySym .sobocinski .imp) (by decide)

/-- Adequacy and $\{p, \neg p\}$-analyticity of Bochvar–Kleene's `bkCalculus p q`
(`MultipleConclusionCalculi.tex`, lines 92–153). -/
theorem bkCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (bkCalculus p q).AdequateForMatrix (logicMatrix .bk) ∧ (bkCalculus p q).IsThetaAnalytic
      {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  have hsub := (schemas_bkCalculus p q).symm.subset
  rw [schemas_bkConjNegCalculus, bkEmptyNegRule_def] at hsub
  simp only [Set.union_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
  obtain ⟨⟨hn1, hn2, hn3, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩, hi1, hi2, hi3, hi4, hi5, hi6,
    hi7, hi8, hi9, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩ := hsub
  refine adequate_analytic_tag (fun T ↦ valD false T (mkUnaryTerm .neg (by decide)))
    (fun _ _ ↦ by rw [logicMatrix_designated, logicDesignated_bk, valD_mem_desOne])
    (bkCalculus_isFinitary p q) (bkCalculus_soundForMatrix p q) rfl rfl
    (fun hnot _ hψ ↦ step_lukNeg_des hn1 hn2 hn3 rfl rfl rfl hnot hψ)
    fun {Ω T} hnot s hs φ ψ hψ ↦ ?_
  have hno := tag_no hn3 hnot
  cases s with
  | bullet => exact (Bool.false_ne_true hs).elim
  | conj =>
    exact solveBin1 hno hnot hpq hψ
      [([0, 2], [4]), ([4], [0]), ([4], [2]), ([1, 3], [5]),
       ([5], [0, 1]), ([5], [2, 3]), ([0, 3], [5]), ([1, 2], [5])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩)
      (evalBinarySym .bk .conj) (by decide)
  | disj =>
    exact solveBin1 hno hnot hpq hψ
      [([1, 3], [5]), ([5], [1]), ([4], [1, 0]), ([5], [3]), ([4], [3, 2]),
       ([1, 2], [4]), ([0, 3], [4]), ([0, 2], [4]), ([4], [0, 2])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩)
      (evalBinarySym .bk .disj) (by decide)
  | imp =>
    exact solveBin1 hno hnot hpq hψ
      [([1, 3], [4]), ([1, 2], [4]), ([0, 2], [4]), ([0, 3], [5]), ([4], [1, 0]),
       ([5], [3]), ([4], [3, 2]), ([5], [0]), ([4, 0], [2])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hi1, hi2, hi3, hi4, hi5, hi6, hi7, hi8, hi9⟩)
      (evalBinarySym .bk .imp) (by decide)

/-- Adequacy and $\{p, \neg p\}$-analyticity of Paraconsistent Weak Kleene's `pwkCalculus p q`
(`MultipleConclusionCalculi.tex`, lines 175–209). -/
theorem pwkCalculus_adequate_and_analytic {p q : P} (hpq : p ≠ q) :
    (pwkCalculus p q).AdequateForMatrix (logicMatrix .pwk) ∧ (pwkCalculus p q).IsThetaAnalytic
      {Term.var (), mkUnaryTerm .neg (by decide) (Term.var ())} := by
  have hsub := (schemas_pwkCalculus p q).symm.subset; dsimp only at hsub
  simp only [Set.insert_subset_iff, Set.singleton_subset_iff] at hsub
  obtain ⟨hn1, hn2, hn3, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hc1, hc2, hc3, hc4, hc5, hc6,
    hc7, hc8, hc9, hi1, hi2, hi3, hi4, hi5, _, hi7, hi8, hi9, hi10⟩ := hsub
  refine adequate_analytic_tag (fun T ↦ valD true T (mkUnaryTerm .neg (by decide)))
    (fun _ _ ↦ by rw [logicMatrix_designated, logicDesignated_pwk, valD_mem_desTwo])
    (pwkCalculus_isFinitary p q) (pwkCalculus_soundForMatrix p q) rfl rfl
    (fun hnot _ hψ ↦ step_lukNeg_des hn2 hn1 hn3 rfl rfl rfl hnot hψ)
    fun {Ω T} hnot s hs φ ψ hψ ↦ ?_
  cases s with
  | bullet => exact (Bool.false_ne_true hs).elim
  | disj =>
    exact solveBin2 hn3 hnot hpq hψ
      [([4], [0, 2]), ([0], [4]), ([2], [4]), ([5], [1, 3]),
       ([0, 1], [5]), ([2, 3], [5]), ([5], [0, 3]), ([5], [1, 2])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8⟩)
      (evalBinarySym .pwk .disj) (by decide)
  | conj =>
    exact solveBin2 hn3 hnot hpq hψ
      [([5], [1, 3]), ([1], [5]), ([1, 0], [4]), ([3], [5]), ([3, 2], [4]),
       ([4], [1, 2]), ([4], [0, 3]), ([4], [0, 2]), ([0, 2], [4])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9⟩)
      (evalBinarySym .pwk .conj) (by decide)
  | imp =>
    exact solveBin2 hn3 hnot hpq hψ
      [([1], [4]), ([2], [4]), ([], [0, 4]), ([0, 1], [5]), ([2, 3], [5]),
       ([5], [1, 3]), ([4], [1, 2]), ([5], [0, 3]), ([5], [0, 2])]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨hi1, hi2, hi3, hi4, hi5, hi7, hi8, hi9, hi10⟩)
      (evalBinarySym .pwk .imp) (by decide)

/-- Self-application $p \bullet_7 p$ separates `0` and `1` in Pałasińska's `logicMatrix .l7`,
witnessing monadicity (`CaseStudies.tex`, lines 1220–1223). -/
theorem l7_selfBullet_isSeparator :
    let sep := mkBinaryTerm (tag := .l7) .bullet (by decide) (Term.var ()) (Term.var ())
    (logicMatrix .l7).IsSeparator sep valZero valHalf ∧ (logicMatrix .l7).Separates
      {Term.var (), sep} ∧ (logicMatrix .l7).IsMonadic := by
  refine monadic_of_sep_desOne (logicMatrix_designated _ ▸ logicDesignated_l7) (Or.inr ?_)
  constructor <;> (rw [realize_mkBinaryTerm, Term.realize_var, logicMatrix_designated,
    logicDesignated_l7, mem_desOne_iff]; decide)

/-- Finite, finitary, adequate, and $\{p, p \bullet_7 p\}$-analytic $\textsc{Set-Set}$ calculus
for Pałasińska's `logicMatrix .l7` (`CaseStudies.tex`, lines 1220–1223). -/
theorem l7_monadicThreeValCalculus_adequate_analytic (P : Type w) [Infinite P] :
    let sep := mkBinaryTerm (tag := .l7) .bullet (by decide) (Term.var ()) (Term.var ())
    let R := monadicThreeValCalculus (logicMatrix .l7) valOne sep P
    R.schemas.Finite ∧ R.IsFinitary ∧ R.AdequateForMatrix (logicMatrix .l7) ∧
      R.IsThetaAnalytic {Term.var (), sep} ∧
      ∀ ⦃Φ Ψ : Set ((logicLanguage .l7).Term P)⦄, (logicMatrix .l7).setSetRel P Φ Ψ →
        SetSetProvableIn R (Term.sepSubtermClosure {Term.var (), sep} (Φ ∪ Ψ)) Φ Ψ := by
  intro sep; exact monadicThreeValCalculus_complete_analytic
    (by rw [logicMatrix_designated, logicDesignated_l7, desOne_def])
    fin3_univ_val l7_selfBullet_isSeparator.1 P
end ConcreteAndL7
end Papers.arxiv_2401_03274
