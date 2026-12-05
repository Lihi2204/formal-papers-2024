module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea De Domenico, Ali Farjami, Krishna
   Manoorkar, Alessandra Palmigiano, Mattia Panettiere, Xiaolong Wang, "Obligations and
   permissions, algebraically", arXiv:2403.03148 (v1), https://arxiv.org/abs/2403.03148. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Sets.Opens
public import Papers.arxiv_2403_03148.DisjunctiveLogics
public import Papers.arxiv_2403_03148.NormativeSystems
public import Papers.arxiv_2403_03148.ProtoRelationalAlgebras

/-!
# Counterexamples for Logical and Normative Permission Claims (`README.md#formalization-notes`)

This module constructs self-contained counterexamples on genuine algebras, topological Heyting
algebras `TopologicalSpace.Opens`, consequence relations, and normative systems satisfying all
standing and local assumptions of *Obligations and permissions, algebraically*
(`arXiv:2403.03148v1`):

1. `Papers.arxiv_2403_03148.cor_A_12_literal_counterexample`: refutes Corollary A.12 under
   Section 2.1's literal definition `IsFullGModel` (`⊢ = ⊨_G` without Font–Jansana reduction).
2. `Papers.arxiv_2403_03148.prop_2_2_even_without_leftInvol_counterexample`: refutes
   Proposition 2.2's `(OR)^◁` rule for both `D_2^c` and `D_4^c` without `¬_Il` (even when `¬_A`,
   `¬_S`, and `⪽_P` hold in addition to `∧_P, ∨_S, ⊤_P, ⊥_P, ¬_W`).
3. `Papers.arxiv_2403_03148.cor_3_5_noninvol_counterexamples`: refutes both items (1) and (2)
   of Corollary 3.5 under all hypotheses of Proposition 3.4 (even when both `(SI)` and `(WO)`
   hold on `(A, ≺)`) without involutive De Morgan negation.

## Main declarations

- `Papers.arxiv_2403_03148.cor_A_12_literal_counterexample`
- `Papers.arxiv_2403_03148.prop_2_2_even_without_leftInvol_counterexample`
- `Papers.arxiv_2403_03148.cor_3_5_noninvol_counterexamples`

## Source correspondence

- `manuscript.tex` (`arXiv:2403.03148v1`): counterexample witnesses
  accompanying unlabelled Corollary A.12 (`manuscript.tex` lines 4062–4070), unlabelled
  Proposition 2.2 (`manuscript.tex` lines 490–508), and unlabelled Corollary 3.5 (`manuscript.tex`
  lines 1219–1228).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical statements and repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2403_03148

open FirstOrder FirstOrder.Language MatrixLogic TopologicalSpace
open CategoryTheory (Bundled)

/-! ### 1. Corollary A.12 under Section 2.1's Literal `IsFullGModel` -/

noncomputable section CorA12Counterexample

private def corA12Lang : Language.{0, 0} where
  Functions
    | 1 => Unit
    | 2 => Unit
    | _ => Empty
  Relations _ := Empty

private lemma isAlg_corA12Lang : corA12Lang.IsAlgebraic := fun _ ↦ by
  dsimp [corA12Lang]; infer_instance

private local instance instCorA12Struct : corA12Lang.Structure (Bool × Bool) where
  funMap {n} f args :=
    match n, f with
    | 0, f => Empty.elim f
    | 1, () => ((args 0).2, (args 0).2)
    | 2, () => ((args 0).1 || (args 1).1, (args 0).2 || (args 1).2)
    | _ + 3, f => Empty.elim f
  RelMap r _ := Empty.elim r

private def corA12OrT : corA12Lang.Term (Fin 2) :=
  Term.func (L := corA12Lang) (l := 2) () ![Term.var 0, Term.var 1]

private def corA12D : Set (Bool × Bool) := {x | x.1 = true}

private def corA12G : Set (Set (Bool × Bool)) := {corA12D, Set.univ}

private def corA12Rel : SetFmlaRelation corA12Lang ℕ :=
  gModelRel (Bool × Bool) corA12G

private lemma isClosureSystem_corA12G : IsClosureSystem corA12G := by
  intro S hS
  by_cases hD : corA12D ∈ S
  · left
    ext x
    simp only [Set.mem_sInter]
    refine ⟨fun h ↦ h corA12D hD, fun hx F hFS ↦ ?_⟩
    rcases hS hFS with rfl | rfl
    · exact hx
    · trivial
  · right
    ext x
    simp only [Set.mem_sInter, Set.mem_univ, iff_true]
    intro F hFS
    rcases hS hFS with rfl | rfl
    · exact absurd hFS hD
    · trivial

private local instance instConseqCorA12 : IsConsequenceRelation corA12Rel where
  refl {_ _} hφ _ _ _ hsub := hsub ⟨_, hφ, rfl⟩
  mono {_ _ _} hΓ hsub k F hF hk := hΓ k F hF ((Set.image_mono hsub).trans hk)
  trans {_ _ _} hΔ hall k F hF hk := hΔ k F hF (by
    rintro _ ⟨ψ, hψ, rfl⟩
    exact hall ψ hψ k F hF hk)
  subst_invariance {_ _} σ hΓ k F hF hk := by
    let k' : corA12Lang.Term ℕ →[corA12Lang] (Bool × Bool) :=
      Term.evalHom (fun p ↦ k (σ p))
    have hk_eq : ∀ t : corA12Lang.Term ℕ, k (t.subst σ) = k' t := fun t ↦ by
      have h1 : k (t.subst σ) = (t.subst σ).realize (fun p ↦ k (Term.var p)) := by
        simpa only [Function.comp_def, Term.realize_var_id] using
          (HomClass.realize_term k (t := t.subst σ) (v := Term.var)).symm
      have h2 : ∀ p, (σ p).realize (fun q ↦ k (Term.var q)) = k (σ p) := fun p ↦ by
        simpa only [Function.comp_def, Term.realize_var_id] using
          HomClass.realize_term k (t := σ p) (v := Term.var)
      simp only [h1, Term.realize_subst, h2, k', Term.evalHom_apply]
    rw [hk_eq]
    refine hΓ k' F hF ?_
    rintro _ ⟨γ, hγ, rfl⟩
    rw [← hk_eq]
    exact hk ⟨γ.subst σ, ⟨γ, hγ, rfl⟩, rfl⟩

private lemma corA12Rel_iff (Γ : Set (corA12Lang.Term ℕ)) (φ : corA12Lang.Term ℕ) :
    corA12Rel Γ φ ↔
      ∀ v : ℕ → Bool × Bool, (∀ γ ∈ Γ, (γ.realize v).1 = true) → (φ.realize v).1 = true := by
  constructor
  · intro h v hv
    refine h (Term.evalHom v) corA12D (Or.inl rfl) ?_
    rintro _ ⟨γ, hγ, rfl⟩
    exact hv γ hγ
  · intro h k F hF hsub
    rcases hF with rfl | rfl
    · have hk : ∀ t : corA12Lang.Term ℕ, k t = t.realize (fun p ↦ k (Term.var p)) := fun t ↦ by
        simpa only [Function.comp_def, Term.realize_var_id] using
          (HomClass.realize_term k (t := t) (v := Term.var)).symm
      rw [corA12D, Set.mem_ofPred_eq, hk φ]
      refine h (fun p ↦ k (Term.var p)) fun γ hγ ↦ ?_
      rw [← hk γ]
      exact hsub ⟨γ, hγ, rfl⟩
    · trivial

private def corA12Vars : corA12Lang.Term ℕ → Set ℕ × Set ℕ
  | Term.var p => ({p}, ∅)
  | Term.func (l := 1) () ts => (∅, (corA12Vars (ts 0)).1 ∪ (corA12Vars (ts 0)).2)
  | Term.func (l := 2) () ts =>
      ((corA12Vars (ts 0)).1 ∪ (corA12Vars (ts 1)).1,
       (corA12Vars (ts 0)).2 ∪ (corA12Vars (ts 1)).2)
  | Term.func (l := 0) f _ => Empty.elim f
  | Term.func (l := _ + 3) f _ => Empty.elim f

private lemma realize_corA12_coord (t : corA12Lang.Term ℕ) (v : ℕ → Bool × Bool) :
    ((t.realize v).1 = true ↔
      (∃ p ∈ (corA12Vars t).1, (v p).1 = true) ∨
        (∃ p ∈ (corA12Vars t).2, (v p).2 = true)) ∧
    ((t.realize v).2 = true ↔
      ∃ p ∈ (corA12Vars t).1 ∪ (corA12Vars t).2, (v p).2 = true) := by
  induction t with
  | var p =>
    simp [corA12Vars]
  | @func l f ts ih =>
    rcases l with _ | _ | _ | l
    · exact Empty.elim f
    · cases f
      obtain ⟨_, ih2⟩ := ih 0
      refine ⟨?_, ?_⟩
      · change ((ts 0).realize v).2 = true ↔ _
        simp [corA12Vars, ih2]
      · change ((ts 0).realize v).2 = true ↔ _
        simp [corA12Vars, ih2]
    · cases f
      obtain ⟨ih0_1, ih0_2⟩ := ih 0
      obtain ⟨ih1_1, ih1_2⟩ := ih 1
      refine ⟨?_, ?_⟩
      · have hfst : ((Term.func (L := corA12Lang) (l := 2) () ts).realize v).1 =
            (((ts 0).realize v).1 || ((ts 1).realize v).1) := rfl
        rw [hfst, Bool.or_eq_true, ih0_1, ih1_1]
        simp only [corA12Vars, Set.mem_union]
        constructor
        · rintro ((⟨p, hp, h⟩ | ⟨p, hp, h⟩) | (⟨p, hp, h⟩ | ⟨p, hp, h⟩))
          · exact Or.inl ⟨p, Or.inl hp, h⟩
          · exact Or.inr ⟨p, Or.inl hp, h⟩
          · exact Or.inl ⟨p, Or.inr hp, h⟩
          · exact Or.inr ⟨p, Or.inr hp, h⟩
        · rintro (⟨p, hp | hp, h⟩ | ⟨p, hp | hp, h⟩)
          · exact Or.inl (Or.inl ⟨p, hp, h⟩)
          · exact Or.inr (Or.inl ⟨p, hp, h⟩)
          · exact Or.inl (Or.inr ⟨p, hp, h⟩)
          · exact Or.inr (Or.inr ⟨p, hp, h⟩)
      · have hsnd : ((Term.func (L := corA12Lang) (l := 2) () ts).realize v).2 =
            (((ts 0).realize v).2 || ((ts 1).realize v).2) := rfl
        rw [hsnd, Bool.or_eq_true, ih0_2, ih1_2]
        simp only [corA12Vars, Set.mem_union]
        constructor
        · rintro (⟨p, hp | hp, h⟩ | ⟨p, hp | hp, h⟩)
          · exact ⟨p, Or.inl (Or.inl hp), h⟩
          · exact ⟨p, Or.inr (Or.inl hp), h⟩
          · exact ⟨p, Or.inl (Or.inr hp), h⟩
          · exact ⟨p, Or.inr (Or.inr hp), h⟩
        · rintro ⟨p, (hp | hp) | (hp | hp), h⟩
          · exact Or.inl ⟨p, Or.inl hp, h⟩
          · exact Or.inr ⟨p, Or.inl hp, h⟩
          · exact Or.inl ⟨p, Or.inr hp, h⟩
          · exact Or.inr ⟨p, Or.inr hp, h⟩
    · exact Empty.elim f

private lemma corA12_realize_eq_of_logicEquiv {φ ψ : corA12Lang.Term ℕ}
    (h : LogicEquiv corA12Rel φ ψ) (v : ℕ → Bool × Bool) :
    φ.realize v = ψ.realize v := by
  have h1_all : ∀ w : ℕ → Bool × Bool, ((φ.realize w).1 = true ↔ (ψ.realize w).1 = true) :=
    fun w ↦ ⟨fun hw ↦ (corA12Rel_iff _ _).mp h.1 w fun _ hγ ↦ (Set.mem_singleton_iff.mp hγ) ▸ hw,
      fun hw ↦ (corA12Rel_iff _ _).mp h.2 w fun _ hγ ↦ (Set.mem_singleton_iff.mp hγ) ▸ hw⟩
  have hS1 : (corA12Vars φ).1 = (corA12Vars ψ).1 := by
    ext p
    have hw := h1_all (fun q ↦ (decide (q = p), false))
    rw [(realize_corA12_coord φ _).1, (realize_corA12_coord ψ _).1] at hw
    simpa using hw
  have hS2 : (corA12Vars φ).2 = (corA12Vars ψ).2 := by
    ext p
    have hw := h1_all (fun q ↦ (false, decide (q = p)))
    rw [(realize_corA12_coord φ _).1, (realize_corA12_coord ψ _).1] at hw
    simpa using hw
  refine Prod.ext (Bool.eq_iff_iff.mpr (h1_all v)) (Bool.eq_iff_iff.mpr ?_)
  rw [(realize_corA12_coord φ v).2, (realize_corA12_coord ψ v).2, hS1, hS2]

private lemma isSelfextensional_corA12Rel : IsSelfextensional corA12Rel := by
  intro n f x y hxy
  have heq : ∀ v : ℕ → Bool × Bool,
      (Term.func f x).realize v = (Term.func f y).realize v := fun v ↦ by
    have hargs : (fun i ↦ (x i).realize v) = (fun i ↦ (y i).realize v) :=
      funext fun i ↦ corA12_realize_eq_of_logicEquiv (hxy i) v
    simp only [Term.realize_func, hargs]
  refine ⟨(corA12Rel_iff _ _).mpr fun v hv ↦ ?_, (corA12Rel_iff _ _).mpr fun v hv ↦ ?_⟩
  · rw [← heq v]; exact hv _ (Set.mem_singleton _)
  · rw [heq v]; exact hv _ (Set.mem_singleton _)

private lemma isDisjunctive_corA12Rel : IsDisjunctive corA12Rel corA12OrT := by
  intro φ ψ χ
  simp only [corA12Rel_iff]
  have hor : ∀ v : ℕ → Bool × Bool,
      ((corA12OrT.applyBin φ ψ).realize v).1 = ((φ.realize v).1 || (ψ.realize v).1) :=
    fun _ ↦ rfl
  constructor
  · rintro ⟨hφ, hψ⟩ v hv
    have hv' := hv _ (Set.mem_singleton _)
    rw [hor, Bool.or_eq_true] at hv'
    rcases hv' with h1 | h2
    · exact hφ v fun _ hγ ↦ (Set.mem_singleton_iff.mp hγ) ▸ h1
    · exact hψ v fun _ hγ ↦ (Set.mem_singleton_iff.mp hγ) ▸ h2
  · intro h
    refine ⟨fun v hv ↦ h v fun _ hγ ↦ ?_, fun v hv ↦ h v fun _ hγ ↦ ?_⟩
    · rcases Set.mem_singleton_iff.mp hγ with rfl
      rw [hor, Bool.or_eq_true]; exact Or.inl (hv _ (Set.mem_singleton _))
    · rcases Set.mem_singleton_iff.mp hγ with rfl
      rw [hor, Bool.or_eq_true]; exact Or.inr (hv _ (Set.mem_singleton _))

private lemma isSuperCompact_corA12Rel : IsSuperCompact corA12Rel := by
  classical
  intro Γ φ hΓ
  let vStar : ℕ → Bool × Bool :=
    fun p ↦ (decide (p ∉ (corA12Vars φ).1), decide (p ∉ (corA12Vars φ).2))
  have hφ_false : (φ.realize vStar).1 = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    rw [(realize_corA12_coord φ vStar).1] at htrue
    rcases htrue with ⟨p, hp, hvp⟩ | ⟨p, hp, hvp⟩
    · exact (decide_eq_true_eq.mp hvp) hp
    · exact (decide_eq_true_eq.mp hvp) hp
  have hnot_all : ¬ ∀ γ ∈ Γ, (γ.realize vStar).1 = true := fun hall ↦ by
    have htrue := (corA12Rel_iff Γ φ).mp hΓ vStar hall
    rw [hφ_false] at htrue
    exact Bool.false_ne_true htrue
  push Not at hnot_all
  obtain ⟨γ, hγΓ, hγ_ne⟩ := hnot_all
  refine ⟨γ, hγΓ, (corA12Rel_iff {γ} φ).mpr fun v hv ↦ ?_⟩
  have hγ_false : ¬ ((γ.realize vStar).1 = true) := hγ_ne
  rw [(realize_corA12_coord γ vStar).1] at hγ_false
  have hγv := hv γ (Set.mem_singleton γ)
  rw [(realize_corA12_coord γ v).1] at hγv
  rw [(realize_corA12_coord φ v).1]
  rcases hγv with ⟨p, hp, hvp⟩ | ⟨p, hp, hvp⟩
  · left
    refine ⟨p, by_contra fun hp' ↦ hγ_false (Or.inl ⟨p, hp, decide_eq_true hp'⟩), hvp⟩
  · right
    refine ⟨p, by_contra fun hp' ↦ hγ_false (Or.inr ⟨p, hp, decide_eq_true hp'⟩), hvp⟩

/-- Counterexample to literal Corollary A.12 (`manuscript.tex` lines 4062–4070 with Section 2.1
line 255): there exist an algebraic signature `L`, a selfextensional, disjunctive, super-compact
consequence relation `R` on `L.Term ℕ`, and a literal full g-model `(Bool × Bool, G)`
(`IsFullGModel R (Bool × Bool) G`, i.e., `⊢ = ⊨_G`) whose Frege relation `≡_G` is not an
`L`-congruence, so `¬ IsFullySelfextensional R`. -/
theorem cor_A_12_literal_counterexample :
    ∃ (L : Language.{0, 0}) (_ : L.Structure (Bool × Bool))
      (R : SetFmlaRelation L ℕ) (_ : IsConsequenceRelation R)
      (orT : L.Term (Fin 2)) (G : Set (Set (Bool × Bool))),
      L.IsAlgebraic ∧
      IsSelfextensional R ∧
      IsDisjunctive R orT ∧
      IsSuperCompact R ∧
      IsFullGModel R (Bool × Bool) G ∧
      ¬ IsCongruenceRel L (fregeRel G) ∧
      ¬ IsFullySelfextensional R := by
  have hfull : IsFullGModel corA12Rel (Bool × Bool) corA12G :=
    ⟨⟨isClosureSystem_corA12G, fun F hF Γ φ k hΓ hsub ↦ hΓ k F hF hsub⟩, rfl⟩
  have hnot_congr : ¬ IsCongruenceRel corA12Lang (fregeRel corA12G) := by
    intro ⟨_, hcon⟩
    have hxy : fregeRel corA12G (false, false) (false, true) := by
      intro F hF
      rcases hF with rfl | rfl
      · simp [corA12D]
      · simp
    have hu := hcon (n := 1) () (x := fun _ ↦ (false, false)) (y := fun _ ↦ (false, true))
      (fun _ ↦ hxy) corA12D (Or.inl rfl)
    simp [corA12D, Structure.funMap] at hu
  exact ⟨corA12Lang, instCorA12Struct, corA12Rel, instConseqCorA12, corA12OrT, corA12G,
    isAlg_corA12Lang, isSelfextensional_corA12Rel, isDisjunctive_corA12Rel,
    isSuperCompact_corA12Rel, hfull, hnot_congr, fun hfs ↦ hnot_congr (hfs corA12G hfull)⟩

end CorA12Counterexample

/-! ### 2 & 3. Parametric Frame Order Logic + Proposition 2.2 & Corollary 3.5 -/

noncomputable section HeytingCounterexamples

private def heytingLang : Language.{0, 0} where
  Functions
    | 0 => Bool
    | 1 => Unit
    | 2 => Option Bool
    | _ + 3 => Empty
  Relations _ := Empty

private local instance instHeytingStruct (H : Type) [Order.Frame H] :
    heytingLang.Structure H where
  funMap {n} f args :=
    match n, f with
    | 0, false => ⊥
    | 0, true => ⊤
    | 1, () => (args 0)ᶜ
    | 2, some false => args 0 ⊓ args 1
    | 2, some true => args 0 ⊔ args 1
    | 2, none => sInf {w : H | args 0 ≤ w ⊔ args 1}
    | _ + 3, f => Empty.elim f
  RelMap r _ := Empty.elim r

private def hBotT : heytingLang.Term Empty :=
  Term.func (L := heytingLang) (l := 0) false Fin.elim0
private def hTopT : heytingLang.Term Empty :=
  Term.func (L := heytingLang) (l := 0) true Fin.elim0
private def hNegT : heytingLang.Term Unit :=
  Term.func (L := heytingLang) (l := 1) () (fun _ ↦ Term.var ())
private def hAndT : heytingLang.Term (Fin 2) :=
  Term.func (L := heytingLang) (l := 2) (some false) ![Term.var 0, Term.var 1]
private def hOrT : heytingLang.Term (Fin 2) :=
  Term.func (L := heytingLang) (l := 2) (some true) ![Term.var 0, Term.var 1]
private def hCoimpT : heytingLang.Term (Fin 2) :=
  Term.func (L := heytingLang) (l := 2) none ![Term.var 0, Term.var 1]

private def heytingRel (H : Type) [Order.Frame H] :
    SetFmlaRelation heytingLang ℕ :=
  fun Γ φ ↦ ∀ v : ℕ → H, (⨅ γ ∈ Γ, γ.realize v) ≤ φ.realize v

private lemma realize_hBot {H : Type} [Order.Frame H] (v : ℕ → H) :
    (applyNullary (P := ℕ) hBotT).realize v = ⊥ := rfl

private lemma realize_hTop {H : Type} [Order.Frame H] (v : ℕ → H) :
    (applyNullary (P := ℕ) hTopT).realize v = ⊤ := rfl

private lemma realize_hNeg {H : Type} [Order.Frame H] (φ : heytingLang.Term ℕ)
    (v : ℕ → H) : (hNegT.applyUnary φ).realize v = (φ.realize v)ᶜ := rfl

private lemma realize_hAnd {H : Type} [Order.Frame H] (φ ψ : heytingLang.Term ℕ)
    (v : ℕ → H) : (hAndT.applyBin φ ψ).realize v = φ.realize v ⊓ ψ.realize v := rfl

private lemma realize_hOr {H : Type} [Order.Frame H] (φ ψ : heytingLang.Term ℕ)
    (v : ℕ → H) : (hOrT.applyBin φ ψ).realize v = φ.realize v ⊔ ψ.realize v := rfl

private lemma realize_hCoimp {H : Type} [Order.Frame H] (φ ψ : heytingLang.Term ℕ)
    (v : ℕ → H) :
    (hCoimpT.applyBin φ ψ).realize v = sInf {w : H | φ.realize v ≤ w ⊔ ψ.realize v} := rfl

private local instance instConseqHeyting (H : Type) [Order.Frame H] :
    IsConsequenceRelation (heytingRel H) where
  refl {_ _} hφ _ := biInf_le _ hφ
  mono {_ _ _} hΓ hsub v := (biInf_mono hsub).trans (hΓ v)
  trans {_ _ _} hΔ hall v := (le_iInf₂ fun ψ hψ ↦ hall ψ hψ v).trans (hΔ v)
  subst_invariance {Γ φ} σ hΓ v := by
    have h := hΓ (fun p ↦ (σ p).realize v)
    rw [← Term.realize_subst] at h
    refine (le_iInf₂ fun γ hγ ↦ ?_).trans h
    have hmem : γ.subst σ ∈ (fun ψ : heytingLang.Term ℕ ↦ ψ.subst σ) '' Γ := ⟨γ, hγ, rfl⟩
    exact (biInf_le (fun t : heytingLang.Term ℕ ↦ t.realize v) hmem).trans_eq
      (Term.realize_subst (t := γ) (tf := σ) (v := v))

private lemma heyting_singleton_iff {H : Type} [Order.Frame H]
    (φ ψ : heytingLang.Term ℕ) :
    heytingRel H {φ} ψ ↔ ∀ v : ℕ → H, φ.realize v ≤ ψ.realize v := by
  simp [heytingRel]

private lemma isSelfextensional_heytingRel (H : Type) [Order.Frame H] :
    IsSelfextensional (heytingRel H) := by
  intro n f x y hxy
  have heq : ∀ v : ℕ → H, (Term.func f x).realize v = (Term.func f y).realize v := fun v ↦ by
    have hargs : (fun i ↦ (x i).realize v) = (fun i ↦ (y i).realize v) :=
      funext fun i ↦ le_antisymm ((heyting_singleton_iff _ _).mp (hxy i).1 v)
        ((heyting_singleton_iff _ _).mp (hxy i).2 v)
    simp only [Term.realize_func, hargs]
  exact ⟨(heyting_singleton_iff _ _).mpr fun v ↦ (heq v).le,
    (heyting_singleton_iff _ _).mpr fun v ↦ (heq v).ge⟩

private lemma heytingRel_props (H : Type) [Order.Frame H] :
    HasConjProp (heytingRel H) hAndT ∧
    HasStrongDisjProp (heytingRel H) hOrT ∧
    HasTopProp (heytingRel H) hTopT ∧
    HasBotProp (heytingRel H) hBotT ∧
    HasWeakNeg (heytingRel H) hNegT ∧
    HasAbsurdNeg (heytingRel H) hNegT ∧
    HasStrongNeg (heytingRel H) hNegT := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro φ ψ; ext χ
    simp only [mem_cn_iff, heytingRel, iInf_singleton, iInf_pair, realize_hAnd]
  · intro Γ φ ψ; ext χ
    simp only [mem_cn_iff, Set.mem_inter_iff, heytingRel, iInf_insert, realize_hOr]
    refine ⟨fun h ↦ ⟨fun v ↦ (inf_le_inf_right _ le_sup_left).trans (h v),
        fun v ↦ (inf_le_inf_right _ le_sup_right).trans (h v)⟩,
      fun ⟨h1, h2⟩ v ↦ ?_⟩
    rw [inf_comm, inf_sup_left]
    exact sup_le (by rw [inf_comm]; exact h1 v) (by rw [inf_comm]; exact h2 v)
  · ext χ
    simp only [mem_cn_iff, heytingRel, iInf_singleton, iInf_emptyset, realize_hTop]
  · ext χ
    simp only [mem_cn_iff, Set.mem_univ, heytingRel, iInf_singleton, realize_hBot,
      bot_le, implies_true]
  · intro φ ψ h
    rw [mem_cn_iff, heyting_singleton_iff] at h ⊢
    intro v
    rw [realize_hNeg, realize_hNeg]
    exact compl_anti (h v)
  · intro φ; ext χ
    simp only [mem_cn_iff, Set.mem_univ, heytingRel, iInf_pair, realize_hNeg,
      inf_compl_eq_bot, bot_le, implies_true]
  · intro φ ψ h
    have hbot : applyNullary (P := ℕ) hBotT ∈ cn (heytingRel H) {φ, ψ} :=
      h ▸ Set.mem_univ _
    rw [mem_cn_iff] at hbot ⊢
    rw [heyting_singleton_iff]
    intro v
    have hv := hbot v
    rw [iInf_pair, realize_hBot, le_bot_iff] at hv
    rw [realize_hNeg, le_compl_iff_disjoint_left, disjoint_iff, inf_comm]
    exact hv

private lemma ici_mem_lFilters_heyting (H : Type) [Order.Frame H] (a : H) :
    Set.Ici a ∈ lFilters (heytingRel H) H := by
  intro Γ φ k hΓ hsub
  have hk : ∀ t : heytingLang.Term ℕ, k t = t.realize (fun p ↦ k (Term.var p)) := fun t ↦ by
    simpa only [Function.comp_def, Term.realize_var_id] using
      (HomClass.realize_term k (t := t) (v := Term.var)).symm
  rw [Set.mem_Ici, hk φ]
  refine (le_iInf₂ fun γ hγ ↦ ?_).trans (hΓ (fun p ↦ k (Term.var p)))
  rw [← hk γ]
  exact hsub ⟨γ, hγ, rfl⟩

private lemma algLe_heyting_iff (H : Type) [Order.Frame H] (a b : H) :
    algLe (heytingRel H) H a b ↔ a ≤ b := by
  refine ⟨fun h ↦ h (Set.Ici a) (ici_mem_lFilters_heyting H a) le_rfl, fun hab F hF ha ↦ ?_⟩
  have hderiv : heytingRel H {Term.var 0} (hOrT.applyBin (Term.var 0) (Term.var 1)) := by
    rw [heyting_singleton_iff]
    intro v; rw [realize_hOr]; exact le_sup_left
  let v : ℕ → H := fun n ↦ if n = 0 then a else b
  have him : Term.evalHom (L := heytingLang) v '' {Term.var 0} ⊆ F := by
    rintro _ ⟨t, ht, rfl⟩
    rcases Set.mem_singleton_iff.mp ht with rfl
    simpa [v] using ha
  have hmem : (hOrT.applyBin (Term.var 0) (Term.var 1)).realize v ∈ F := by
    simpa only [Term.evalHom_apply] using hF (Term.evalHom (L := heytingLang) v) hderiv him
  rw [realize_hOr] at hmem
  simpa [v, sup_eq_right.mpr hab] using hmem

private lemma mem_algClass_heyting (H : Type) [Order.Frame H] :
    Bundled.of (c := heytingLang.Structure) H ∈ algClass (heytingRel H) :=
  fun (a : H) (b : H) h ↦ @le_antisymm H _ a b
    ((algLe_heyting_iff H a b).mp fun F hF ha ↦ (h F hF).mp ha)
    ((algLe_heyting_iff H b a).mp fun F hF hb ↦ (h F hF).mpr hb)

/-! #### Topology 1 on `Fin 3`: `{∅, {0}, {1}, {0, 1}, {0, 1, 2}}` -/

private structure Top1Pt where
  val : Fin 3
  deriving DecidableEq

private local instance instTopSpaceTop1 : TopologicalSpace Top1Pt where
  IsOpen U := ⟨2⟩ ∈ U → U = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter U V hU hV h2 := by
    rw [hU h2.1, hV h2.2, Set.univ_inter]
  isOpen_sUnion _ hS h2 := by
    obtain ⟨U, hUS, h2U⟩ := h2
    exact Set.eq_univ_of_subset (Set.subset_sUnion_of_mem hUS) (hS U hUS h2U)

private def top1U0 : Opens Top1Pt :=
  ⟨{⟨0⟩}, fun h ↦ by simp at h⟩

private def top1U1 : Opens Top1Pt :=
  ⟨{⟨1⟩}, fun h ↦ by simp at h⟩

private lemma top1_inf_eq_bot : top1U0 ⊓ top1U1 = ⊥ := by
  ext ⟨i⟩
  change (⟨i⟩ : Top1Pt) ∈ ({⟨0⟩} : Set Top1Pt) ∩ {⟨1⟩} ↔ False
  fin_cases i <;> simp

private lemma mem_inf_compl_false {X : Type*} [TopologicalSpace X] {u : Opens X} {x : X}
    (hu : x ∈ u) (huc : x ∈ uᶜ) : False := by
  have hmem : x ∈ (u ⊓ uᶜ : Opens X) := ⟨hu, huc⟩
  rw [inf_compl_eq_bot] at hmem
  exact hmem

private lemma top1_compl_u0 : top1U0ᶜ = top1U1 := by
  refine le_antisymm ?_ (le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr top1_inf_eq_bot))
  intro ⟨i⟩ hx
  have hnot2 : (⟨2⟩ : Top1Pt) ∉ (top1U0ᶜ : Opens Top1Pt) := fun h2 ↦ by
    have huniv : (top1U0ᶜ : Opens Top1Pt).carrier = Set.univ := (top1U0ᶜ).is_open' h2
    have h0mem : (⟨0⟩ : Top1Pt) ∈ (top1U0ᶜ : Opens Top1Pt) :=
      show (⟨0⟩ : Top1Pt) ∈ (top1U0ᶜ : Opens Top1Pt).carrier from huniv ▸ Set.mem_univ _
    exact mem_inf_compl_false (u := top1U0) (x := ⟨0⟩) rfl h0mem
  fin_cases i
  · exact False.elim (mem_inf_compl_false (u := top1U0) (x := ⟨0⟩) rfl hx)
  · exact rfl
  · exact False.elim (hnot2 hx)

private lemma top1_compl_u1 : top1U1ᶜ = top1U0 := by
  refine le_antisymm ?_ (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr top1_inf_eq_bot))
  intro ⟨i⟩ hx
  have hnot2 : (⟨2⟩ : Top1Pt) ∉ (top1U1ᶜ : Opens Top1Pt) := fun h2 ↦ by
    have huniv : (top1U1ᶜ : Opens Top1Pt).carrier = Set.univ := (top1U1ᶜ).is_open' h2
    have h1mem : (⟨1⟩ : Top1Pt) ∈ (top1U1ᶜ : Opens Top1Pt) :=
      show (⟨1⟩ : Top1Pt) ∈ (top1U1ᶜ : Opens Top1Pt).carrier from huniv ▸ Set.mem_univ _
    exact mem_inf_compl_false (u := top1U1) (x := ⟨1⟩) rfl h1mem
  fin_cases i
  · exact rfl
  · exact False.elim (mem_inf_compl_false (u := top1U1) (x := ⟨1⟩) rfl hx)
  · exact False.elim (hnot2 hx)

private lemma top1_top_not_le_sup : ¬ ((⊤ : Opens Top1Pt) ≤ top1U0 ⊔ top1U1) := by
  intro hle
  have h2 : (⟨2⟩ : Top1Pt) ∈ (top1U0 ⊔ top1U1 : Opens Top1Pt) := hle (Set.mem_univ _)
  change (⟨2⟩ : Top1Pt) ∈ ({⟨0⟩} : Set Top1Pt) ∪ {⟨1⟩} at h2
  simp at h2

private lemma top1_sInf_coimp_le_iff (U V W₀ : Opens Top1Pt) :
    sInf {W : Opens Top1Pt | U ≤ W ⊔ V} ≤ W₀ ↔ U ≤ W₀ ⊔ V := by
  refine ⟨fun hle x hxU ↦ ?_, fun hle ↦ sInf_le hle⟩
  by_cases hxV : x ∈ V
  · exact Or.inr hxV
  · refine Or.inl (hle ?_)
    let J : Opens Top1Pt :=
      ⟨⋂ (W : Opens Top1Pt) (_ : U ≤ W ⊔ V), (W : Set Top1Pt), fun h2 ↦
        Set.eq_univ_of_forall fun y ↦ Set.mem_iInter₂.mpr fun W hW ↦ by
          have hWu : (W : Set Top1Pt) = Set.univ := W.is_open' (Set.mem_iInter₂.mp h2 W hW)
          exact hWu ▸ Set.mem_univ y⟩
    have hJle : J ≤ sInf {W : Opens Top1Pt | U ≤ W ⊔ V} :=
      le_sInf fun W hW y hy ↦ Set.mem_iInter₂.mp hy W hW
    exact hJle (Set.mem_iInter₂.mpr fun W hW ↦ (hW hxU).resolve_right hxV)

private lemma hasCoImpProp_top1 : HasCoImpProp (heytingRel (Opens Top1Pt)) hCoimpT := by
  intro φ ψ χ
  simp only [mem_cn_iff, heyting_singleton_iff, realize_hCoimp, top1_sInf_coimp_le_iff]
  refine ⟨fun h δ hδ ↦ ?_, fun h v ↦ ?_⟩
  · rcases hδ with ⟨hχ, hψ⟩
    rw [mem_cn_iff, heyting_singleton_iff] at hχ hψ ⊢
    exact fun v ↦ (h v).trans (sup_le (hχ v) (hψ v))
  · have hmem : hOrT.applyBin χ ψ ∈
        cn (heytingRel (Opens Top1Pt)) {χ} ∩ cn (heytingRel (Opens Top1Pt)) {ψ} := by
      refine ⟨?_, ?_⟩
      · rw [mem_cn_iff, heyting_singleton_iff]; intro u; rw [realize_hOr]; exact le_sup_left
      · rw [mem_cn_iff, heyting_singleton_iff]; intro u; rw [realize_hOr]; exact le_sup_right
    have hφ := h hmem
    rw [mem_cn_iff, heyting_singleton_iff] at hφ
    simpa only [realize_hOr] using hφ v

/-- Counterexample to Proposition 2.2 even cases `D_2^c, D_4^c` (`manuscript.tex` lines 490–508):
there exist an algebraic signature `L`, connectives `⊤, ⊥, ∧, ∨, ⪽, ¬`, and a selfextensional
consequence relation `R` satisfying `(∧_P), (∨_S), (⊤_P), (⊥_P), (¬_W)` (and even `(¬_A)`,
`(¬_S)`, and `(⪽_P)`) together with a normative system `N` where `(OR)^◁` fails for both `D_2^c`
(`useCT = false`) and `D_4^c` (`useCT = true`) because `(¬_Il)` fails. -/
theorem prop_2_2_even_without_leftInvol_counterexample :
    ∃ (L : Language.{0, 0}) (R : SetFmlaRelation L ℕ) (_ : IsConsequenceRelation R)
      (topT botT : L.Term Empty) (andT orT coimpT : L.Term (Fin 2)) (negT : L.Term Unit),
      IsSelfextensional R ∧
      HasConjProp R andT ∧ HasStrongDisjProp R orT ∧ HasCoImpProp R coimpT ∧
      HasTopProp R topT ∧ HasBotProp R botT ∧
      HasWeakNeg R negT ∧ HasAbsurdNeg R negT ∧ HasStrongNeg R negT ∧
      ∃ (N : NormativeSystem L ℕ) (α β φ : L.Term ℕ),
        ∀ useCT : Bool,
          let Dic := (dualNegPerm R (normClosureSet R topT andT orT true useCT N))ᶜ
          (α, φ) ∈ Dic ∧ (β, φ) ∈ Dic ∧ (andT.applyBin α β, φ) ∉ Dic := by
  let R := heytingRel (Opens Top1Pt)
  obtain ⟨hand, hor, htop, hbot, hneg, habs, hsneg⟩ := heytingRel_props (Opens Top1Pt)
  refine ⟨heytingLang, R, instConseqHeyting (Opens Top1Pt), hTopT, hBotT, hAndT, hOrT, hCoimpT,
    hNegT, isSelfextensional_heytingRel (Opens Top1Pt), hand, hor, hasCoImpProp_top1, htop, hbot,
    hneg, habs, hsneg, ?_⟩
  let α : heytingLang.Term ℕ := Term.var 0
  let β : heytingLang.Term ℕ := Term.var 1
  let φ : heytingLang.Term ℕ := hOrT.applyBin α β
  let N : NormativeSystem heytingLang ℕ :=
    {(hNegT.applyUnary α, φ), (hNegT.applyUnary β, φ)}
  refine ⟨N, α, β, φ, fun useCT ↦ ?_⟩
  let Ni := normClosureSet R hTopT hAndT hOrT true useCT N
  have hmem_var : ∀ (ξ : heytingLang.Term ℕ),
      (hNegT.applyUnary ξ, φ) ∈ N → (ξ, φ) ∈ (dualNegPerm R Ni)ᶜ := fun ξ hbase ↦ by
    refine (mem_dualNegPerm_compl_iff R Ni ξ φ).mpr fun γ hcn ↦ ?_
    have hcn' : cn R {γ, ξ} = Set.univ := by rw [Set.pair_comm]; exact hcn
    exact NormClosure.si (NormClosure.base hbase) (hsneg γ ξ hcn')
  have hα : (α, φ) ∈ (dualNegPerm R Ni)ᶜ := hmem_var α (Or.inl rfl)
  have hβ : (β, φ) ∈ (dualNegPerm R Ni)ᶜ := hmem_var β (Or.inr rfl)
  refine ⟨hα, hβ, fun hboth ↦ ?_⟩
  let vStar : ℕ → Opens Top1Pt := fun n ↦ if n = 0 then top1U0 else if n = 1 then top1U1 else ⊥
  have hinv : ∀ p : heytingLang.Term ℕ × heytingLang.Term ℕ,
      p ∈ Ni → p.1.realize vStar ≤ p.2.realize vStar := by
    intro p hp
    induction hp with
    | base hN =>
      rcases hN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only
        rw [realize_hNeg, realize_hOr]
        simp [α, β, vStar, top1_compl_u0]
      · dsimp only
        rw [realize_hNeg, realize_hOr]
        simp [α, β, vStar, top1_compl_u1]
    | top_rule => exact le_rfl
    | si _ hle ih => exact ((heyting_singleton_iff _ _).mp hle vStar).trans ih
    | wo _ hle ih => exact ih.trans ((heyting_singleton_iff _ _).mp hle vStar)
    | and_rule _ _ ih1 ih2 => dsimp only at ih1 ih2 ⊢; rw [realize_hAnd]; exact le_inf ih1 ih2
    | or_rule hor_eq _ _ ih1 ih2 =>
      injection hor_eq with hor_eq'
      subst hor_eq'
      dsimp only at ih1 ih2 ⊢
      rw [realize_hOr]
      exact sup_le ih1 ih2
    | ct _ _ _ ih1 ih2 =>
      dsimp only at ih1 ih2 ⊢
      rw [realize_hAnd] at ih2
      exact (le_inf le_rfl ih1).trans ih2
  have hn_in : (hNegT.applyUnary (hAndT.applyBin α β), φ) ∈ Ni :=
    (mem_dualNegPerm_compl_iff R Ni _ φ).mp hboth _ (habs (hAndT.applyBin α β))
  have hle := hinv _ hn_in
  dsimp only at hle
  rw [realize_hNeg, realize_hAnd, realize_hOr] at hle
  simp only [α, β, vStar, Term.realize_var, ↓reduceIte, Nat.one_ne_zero,
    top1_inf_eq_bot, compl_bot] at hle
  exact top1_top_not_le_sup hle

/-! #### Topology 2 on `Fin 3`: `{∅, {2}, {0, 2}, {1, 2}, {0, 1, 2}}` -/

private structure Top2Pt where
  val : Fin 3
  deriving DecidableEq

private local instance instTopSpaceTop2 : TopologicalSpace Top2Pt where
  IsOpen U := U.Nonempty → ⟨2⟩ ∈ U
  isOpen_univ _ := Set.mem_univ _
  isOpen_inter _ _ hU hV := fun ⟨x, hx⟩ ↦ ⟨hU ⟨x, hx.1⟩, hV ⟨x, hx.2⟩⟩
  isOpen_sUnion _ hS := fun ⟨x, U, hUS, hxU⟩ ↦ ⟨U, hUS, hS U hUS ⟨x, hxU⟩⟩

private def top2W0 : Opens Top2Pt :=
  ⟨{⟨0⟩, ⟨2⟩}, fun _ ↦ Or.inr rfl⟩

private def top2W1 : Opens Top2Pt :=
  ⟨{⟨1⟩, ⟨2⟩}, fun _ ↦ Or.inr rfl⟩

private lemma top2_compl_eq_bot_of_ne_bot {z : Opens Top2Pt} (hz : z ≠ ⊥) : zᶜ = ⊥ := by
  have hne : (z : Set Top2Pt).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hz (Opens.ext hemp)
  have h2z : (⟨2⟩ : Top2Pt) ∈ z := z.2 hne
  ext x
  simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
  intro hxc
  have h2zc : (⟨2⟩ : Top2Pt) ∈ zᶜ := (zᶜ).2 ⟨x, hxc⟩
  exact mem_inf_compl_false h2z h2zc

private lemma top2_w0_not_le_inf : ¬ (top2W0 ≤ top2W0 ⊓ top2W1) := by
  intro hle
  have h0 : (⟨0⟩ : Top2Pt) ∈ (top2W0 ⊓ top2W1 : Opens Top2Pt) := hle (Or.inl rfl)
  change (⟨0⟩ : Top2Pt) ∈ ({⟨0⟩, ⟨2⟩} : Set Top2Pt) ∩ {⟨1⟩, ⟨2⟩} at h0
  simp at h0

private lemma top2_w1_not_le_inf : ¬ (top2W1 ≤ top2W0 ⊓ top2W1) := by
  intro hle
  have h1 : (⟨1⟩ : Top2Pt) ∈ (top2W0 ⊓ top2W1 : Opens Top2Pt) := hle (Or.inl rfl)
  change (⟨1⟩ : Top2Pt) ∈ ({⟨0⟩, ⟨2⟩} : Set Top2Pt) ∩ {⟨1⟩, ⟨2⟩} at h1
  simp at h1

private lemma top2_w0_not_le_bot : ¬ (top2W0 ≤ ⊥) := by
  intro hle
  exact hle (Or.inl rfl)

private lemma top2_w1_not_le_bot : ¬ (top2W1 ≤ ⊥) := by
  intro hle
  exact hle (Or.inl rfl)

/-- Counterexamples to both parts (1) and (2) of Corollary 3.5 (`manuscript.tex` lines 1219–1228)
under all hypotheses of Proposition 3.4 (plus both `(SI)` and `(WO)` on `≺`) on genuine
topological Heyting algebras `Opens X`:
- Part (1): `≺₁` satisfies `(SI)` and `(WO)`, yet `PrecontactAND (compatPrecontact ... ≺₁)` holds
  while `SubordAND ≺₁` fails.
- Part (2): `≺₂` satisfies `(SI)` and `(WO)`, yet `SubordOR ≺₂` holds while
  `DualPrecontactOR (compatDualPrecontact ... ≺₂)` fails. -/
theorem cor_3_5_noninvol_counterexamples :
    (∃ (X₁ : Type) (_ : TopologicalSpace X₁) (L₁ : Language.{0, 0})
       (_ : L₁.Structure (Opens X₁)) (R₁ : SetFmlaRelation L₁ ℕ)
       (_ : IsConsequenceRelation R₁) (botT : L₁.Term Empty)
       (andT : L₁.Term (Fin 2)) (negT : L₁.Term Unit)
       (hA₁ : Bundled.of (c := L₁.Structure) (Opens X₁) ∈ algClass R₁)
       (r₁ : Opens X₁ → Opens X₁ → Prop),
       IsSelfextensional R₁ ∧ HasConjProp R₁ andT ∧ HasBotProp R₁ botT ∧
       HasAbsurdNeg R₁ negT ∧ HasStrongNeg R₁ negT ∧
       @SubordSI (Opens X₁) (algPartialOrder R₁ hA₁).toPreorder r₁ ∧
       @SubordWO (Opens X₁) (algPartialOrder R₁ hA₁).toPreorder r₁ ∧
       PrecontactAND (compatPrecontact R₁ (Opens X₁) r₁) ∧
       ¬ SubordAND r₁) ∧
    (∃ (X₂ : Type) (_ : TopologicalSpace X₂) (L₂ : Language.{0, 0})
       (_ : L₂.Structure (Opens X₂)) (R₂ : SetFmlaRelation L₂ ℕ)
       (_ : IsConsequenceRelation R₂) (botT : L₂.Term Empty)
       (andT : L₂.Term (Fin 2)) (negT : L₂.Term Unit)
       (hA₂ : Bundled.of (c := L₂.Structure) (Opens X₂) ∈ algClass R₂)
       (r₂ : Opens X₂ → Opens X₂ → Prop),
       IsSelfextensional R₂ ∧ HasConjProp R₂ andT ∧ HasBotProp R₂ botT ∧
       HasAbsurdNeg R₂ negT ∧ HasStrongNeg R₂ negT ∧
       @SubordSI (Opens X₂) (algPartialOrder R₂ hA₂).toPreorder r₂ ∧
       @SubordWO (Opens X₂) (algPartialOrder R₂ hA₂).toPreorder r₂ ∧
       SubordOR r₂ ∧
       ¬ DualPrecontactOR (compatDualPrecontact R₂ (Opens X₂) r₂)) := by
  refine ⟨?_, ?_⟩
  · let R₁ := heytingRel (Opens Top2Pt)
    obtain ⟨hand₁, _, _, hbot₁, _, habs₁, hsneg₁⟩ := heytingRel_props (Opens Top2Pt)
    have hA₁ := mem_algClass_heyting (Opens Top2Pt)
    let r₁ : Opens Top2Pt → Opens Top2Pt → Prop := fun _ y ↦ top2W0 ≤ y ∨ top2W1 ≤ y
    have hsi₁ : @SubordSI (Opens Top2Pt) (algPartialOrder R₁ hA₁).toPreorder r₁ :=
      fun _ _ _ _ h ↦ h
    have hwo₁ : @SubordWO (Opens Top2Pt) (algPartialOrder R₁ hA₁).toPreorder r₁ := by
      intro b x y hbx hxy
      have hle : x ≤ y := (algLe_heyting_iff (Opens Top2Pt) x y).mp hxy
      exact hbx.elim (fun h ↦ Or.inl (h.trans hle)) (fun h ↦ Or.inr (h.trans hle))
    have hc_iff : ∀ a b : Opens Top2Pt,
        compatPrecontact R₁ (Opens Top2Pt) r₁ a b ↔ ¬ r₁ a bᶜ :=
      (prop_3_4 hand₁ hbot₁ habs₁ hsneg₁ hA₁ r₁).1 hwo₁
    have hnc_iff : ∀ x z : Opens Top2Pt,
        ¬ compatPrecontact R₁ (Opens Top2Pt) r₁ x z ↔ z = ⊥ := by
      intro x z
      rw [hc_iff x z, not_not]
      by_cases hz : z = ⊥
      · subst hz
        simp [r₁, compl_bot]
      · rw [top2_compl_eq_bot_of_ne_bot hz]
        exact ⟨fun h ↦ False.elim (h.elim top2_w0_not_le_bot top2_w1_not_le_bot),
          fun h ↦ absurd h hz⟩
    have hpand : PrecontactAND (compatPrecontact R₁ (Opens Top2Pt) r₁) := by
      intro a y z hy hz
      rw [hnc_iff] at hy hz ⊢
      simp [hy, hz]
    have hnot_and : ¬ SubordAND r₁ := fun hand ↦ by
      rcases hand (a := ⊥) (x := top2W0) (y := top2W1) (Or.inl le_rfl) (Or.inr le_rfl) with h0 | h1
      · exact top2_w0_not_le_inf h0
      · exact top2_w1_not_le_inf h1
    exact ⟨Top2Pt, instTopSpaceTop2, heytingLang, instHeytingStruct (Opens Top2Pt), R₁,
      instConseqHeyting (Opens Top2Pt), hBotT, hAndT, hNegT, hA₁, r₁,
      isSelfextensional_heytingRel (Opens Top2Pt), hand₁, hbot₁, habs₁, hsneg₁,
      hsi₁, hwo₁, hpand, hnot_and⟩
  · let R₂ := heytingRel (Opens Top1Pt)
    obtain ⟨hand₂, _, _, hbot₂, _, habs₂, hsneg₂⟩ := heytingRel_props (Opens Top1Pt)
    have hA₂ := mem_algClass_heyting (Opens Top1Pt)
    let r₂ : Opens Top1Pt → Opens Top1Pt → Prop := fun x _ ↦ x ≤ top1U0 ⊔ top1U1
    have hsi₂ : @SubordSI (Opens Top1Pt) (algPartialOrder R₂ hA₂).toPreorder r₂ := by
      intro a b x hab hbx
      exact ((algLe_heyting_iff (Opens Top1Pt) a b).mp hab).trans hbx
    have hwo₂ : @SubordWO (Opens Top1Pt) (algPartialOrder R₂ hA₂).toPreorder r₂ :=
      fun _ _ _ h _ ↦ h
    have hd_iff : ∀ a b : Opens Top1Pt,
        compatDualPrecontact R₂ (Opens Top1Pt) r₂ a b ↔ ¬ r₂ aᶜ b :=
      (prop_3_4 hand₂ hbot₂ habs₂ hsneg₂ hA₂ r₂).2 hsi₂
    have hor₂ : SubordOR r₂ := fun _ _ _ ha hb ↦ sup_le ha hb
    have hnot_dor : ¬ DualPrecontactOR (compatDualPrecontact R₂ (Opens Top1Pt) r₂) := by
      intro hdor
      have hu0 : ¬ compatDualPrecontact R₂ (Opens Top1Pt) r₂ top1U0 ⊥ := by
        rw [hd_iff, not_not]; simp [r₂, top1_compl_u0]
      have hu1 : ¬ compatDualPrecontact R₂ (Opens Top1Pt) r₂ top1U1 ⊥ := by
        rw [hd_iff, not_not]; simp [r₂, top1_compl_u1]
      have h01 := hdor hu0 hu1
      rw [hd_iff, not_not, top1_inf_eq_bot, compl_bot] at h01
      exact top1_top_not_le_sup h01
    exact ⟨Top1Pt, instTopSpaceTop1, heytingLang, instHeytingStruct (Opens Top1Pt), R₂,
      instConseqHeyting (Opens Top1Pt), hBotT, hAndT, hNegT, hA₂, r₂,
      isSelfextensional_heytingRel (Opens Top1Pt), hand₂, hbot₂, habs₂, hsneg₂,
      hsi₂, hwo₂, hor₂, hnot_dor⟩

end HeytingCounterexamples

end Papers.arxiv_2403_03148
