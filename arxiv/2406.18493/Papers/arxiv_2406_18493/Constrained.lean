module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cynthia Kop, "A weakly monotonic, logically
   constrained, HORPO-variant", arXiv:2406.18493, https://arxiv.org/abs/2406.18493. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18493.LCSTRS
public import Papers.arxiv_2406_18493.Termination

/-!
# Constrained HORPO for LCSTRSs, Coverage, and Constrained Reduction Pair Theorem

Formalization of Section 3 (`sec:constrained`, `main.tex:499-668`) of Cynthia Kop,
*A weakly monotonic, logically constrained, HORPO-variant* (`arXiv:2406.18493`),
including the Section 3.1 ingredients, the Section 3.2 mutually recursive constrained
relations (`succeq_φ^L`, `succ_φ^L`, `succsucc_φ^L`), the Section 3.3 extended
precedence and Coverage Lemma (`main.tex:592-600`), and the concluding theorem
(`main.tex:667`) that `(succeq, succ)` forms a constrained reduction pair.

## Main definitions

* `Papers.arxiv_2406_18493.ConstrainedHORPOData`: precedence on non-value symbols,
  filter satisfying `π(f) = {0, …, m - 1}` on theory symbols, and compatible value
  orderings `(▸_ι, ≥_ι)` (`main.tex:504-519`).
* `Papers.arxiv_2406_18493.ConstrainedDecRel`, `ConstrainedGe`, `ConstrainedGt`,
  `ConstrainedRpo`: mutually recursive constrained HORPO relations (`main.tex:521-575`).
* `Papers.arxiv_2406_18493.ConstrainedHORPOData.toHORPOSystem`: Section 3.3 extension
  of the precedence to all symbols including values (`main.tex:579-590`, with the
  repaired transitive value clause).

## Main results

* `Papers.arxiv_2406_18493.calcStep_sub_ge`: `→_κ ⊆ ⊒` under the extended precedence.
* `Papers.arxiv_2406_18493.constrained_coverage`: Coverage Lemma (`main.tex:592-600`).
* `Papers.arxiv_2406_18493.constrainedHORPO_isConstrainedReductionPair`: Main Theorem
  (`main.tex:667`), proving that `(ConstrainedGeSameType, ConstrainedGtSameType)` is a
  constrained reduction pair in the sense of Definition 1 (`def:redpair`).
-/

public section

namespace Papers.arxiv_2406_18493

universe u v w

/-! ### Section 3.1: Ingredients (`main.tex:504-519`) -/

/-- Ingredients for constrained HORPO on an LCSTRS (`main.tex:504-519`). -/
structure ConstrainedHORPOData {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) where
  /-- Precedence quasi-ordering `⊵` on non-value symbols. -/
  precLe : Sym → Sym → Prop
  /-- Reflexivity of `⊵` on non-value symbols. -/
  precLe_refl : ∀ f, ¬ L.isValue f → precLe f f
  /-- Transitivity of `⊵` on non-value symbols. -/
  precLe_trans : ∀ {f g h}, ¬ L.isValue f → ¬ L.isValue g → ¬ L.isValue h →
    precLe f g → precLe g h → precLe f h
  /-- Well-foundedness of the strict precedence on non-value symbols. -/
  precGt_wf : Relation.Terminating
    (fun f g ↦ ¬ L.isValue f ∧ ¬ L.isValue g ∧ precLe f g ∧ ¬ precLe g f)
  /-- Maximal arity of equivalent non-value symbols is bounded (`main.tex:509-510`). -/
  arity_bounded : ∀ f, ¬ L.isValue f →
    ∃ B, ∀ g, ¬ L.isValue g → precLe f g → precLe g f → arity (L.symType g) ≤ B
  /-- Filter `π(f) ⊆ {0, …, arity(f) - 1}`. -/
  filter : Sym → Finset ℕ
  /-- Every regarded argument index is strictly below maximal arity. -/
  filter_subset : ∀ f, filter f ⊆ Finset.range (arity (L.symType f))
  /-- Theory symbols regard all of their arguments (`main.tex:511-512`). -/
  filter_theory : ∀ f, L.isTheory f → filter f = Finset.range (arity (L.symType f))
  /-- Well-founded strict value ordering `▸_ι` for each sort `ι` (`main.tex:513`). -/
  valGt : Base → Sym → Sym → Prop
  /-- Value quasi-ordering `≥_ι` for each sort `ι` (`main.tex:514`). -/
  valGe : Base → Sym → Sym → Prop
  /-- `valGt ι` relates only values of sort `ι`. -/
  valGt_isValue : ∀ {ι v₁ v₂}, valGt ι v₁ v₂ →
    L.isValue v₁ ∧ L.symType v₁ = .base ι ∧ L.isValue v₂ ∧ L.symType v₂ = .base ι
  /-- Irreflexivity of `valGt ι`. -/
  valGt_irrefl : ∀ {ι v}, ¬ valGt ι v v
  /-- Transitivity of `valGt ι`. -/
  valGt_trans : ∀ {ι v₁ v₂ v₃}, valGt ι v₁ v₂ → valGt ι v₂ v₃ → valGt ι v₁ v₃
  /-- Well-foundedness of `valGt ι` for every sort `ι`. -/
  valGt_wf : ∀ ι, Relation.Terminating (valGt ι)
  /-- Reflexivity of `valGe ι` on values of sort `ι`. -/
  valGe_refl : ∀ {ι v}, L.isValue v → L.symType v = .base ι → valGe ι v v
  /-- Transitivity of `valGe ι`. -/
  valGe_trans : ∀ {ι v₁ v₂ v₃}, valGe ι v₁ v₂ → valGe ι v₂ v₃ → valGe ι v₁ v₃
  /-- Compatibility between `valGe ι` and `valGt ι` (`main.tex:514-516`). -/
  valGe_compat : ∀ {ι v₁ v₂},
    L.isValue v₁ → L.symType v₁ = .base ι →
    L.isValue v₂ → L.symType v₂ = .base ι →
    valGe ι v₁ v₂ →
    valGt ι v₁ v₂ ∨ v₁ = v₂ ∨ ((∀ w, ¬ valGt ι v₁ w) ∧ (∀ w, ¬ valGt ι v₂ w))

/-- Strict value ordering `v₁ ▸ v₂` across all sorts (`main.tex:518`). -/
@[expose] public def ConstrainedHORPOData.valGtAny {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) (v₁ v₂ : Sym) : Prop :=
  ∃ ι, D.valGt ι v₁ v₂

/-- Weak value ordering `v₁ ≥ v₂` across all sorts (`main.tex:518-519`). -/
@[expose] public def ConstrainedHORPOData.valGeAny {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) (v₁ v₂ : Sym) : Prop :=
  ∃ ι, D.valGe ι v₁ v₂

/-- A value `v` is minimal with respect to `▸` (`main.tex:516`). -/
@[expose] public def ConstrainedHORPOData.IsMinimalVal {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) (v : Sym) : Prop :=
  L.isValue v ∧ ∀ w, ¬ D.valGtAny v w

/-- Strict precedence `f ⊳ g` on non-value symbols. -/
@[expose] public def ConstrainedHORPOData.nvPrecGt {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) (f g : Sym) : Prop :=
  ¬ L.isValue f ∧ ¬ L.isValue g ∧ D.precLe f g ∧ ¬ D.precLe g f

/-- Precedence equivalence `f ≡ g` on non-value symbols. -/
@[expose] public def ConstrainedHORPOData.nvPrecEq {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) (f g : Sym) : Prop :=
  ¬ L.isValue f ∧ ¬ L.isValue g ∧ D.precLe f g ∧ D.precLe g f

/-! ### Section 3.3 (first part): Extended precedence and `HORPOSystem` -/

/-- Extended precedence `⊵` on all symbols (non-values and values), repairing the
transitivity failure of `main.tex:584` by placing minimal values below all values
(while keeping all non-values strictly above all values, `main.tex:582-583`). -/
@[expose] public def ConstrainedHORPOData.extPrecLe {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) (f g : Sym) : Prop :=
  (¬ L.isValue f ∧ ¬ L.isValue g ∧ D.precLe f g) ∨
  (¬ L.isValue f ∧ L.isValue g) ∨
  (L.isValue f ∧ L.isValue g ∧ (D.IsMinimalVal g ∨ D.valGtAny f g ∨ f = g))

private theorem valGtAny_trans {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L} {v₁ v₂ v₃ : Sym}
    (h₁ : D.valGtAny v₁ v₂) (h₂ : D.valGtAny v₂ v₃) :
    D.valGtAny v₁ v₃ := by
  obtain ⟨ι₁, hgt₁⟩ := h₁
  obtain ⟨ι₂, hgt₂⟩ := h₂
  have hs₁ := (D.valGt_isValue hgt₁).2.2.2
  have hs₂ := (D.valGt_isValue hgt₂).2.1
  have hι : ι₁ = ι₂ := by
    have heq := hs₁.symm.trans hs₂
    injection heq
  subst hι
  exact ⟨ι₁, D.valGt_trans hgt₁ hgt₂⟩

private theorem extPrecLe_refl {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) (f : Sym) :
    D.extPrecLe f f := by
  by_cases hf : L.isValue f
  · exact Or.inr (Or.inr ⟨hf, hf, Or.inr (Or.inr rfl)⟩)
  · exact Or.inl ⟨hf, hf, D.precLe_refl f hf⟩

private theorem extPrecLe_trans {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L} {f g h : Sym}
    (h₁ : D.extPrecLe f g) (h₂ : D.extPrecLe g h) :
    D.extPrecLe f h := by
  rcases h₁ with ⟨hnf, hng, hfg⟩ | ⟨hnf, hvg⟩ | ⟨hvf, hvg, hfg⟩
  · rcases h₂ with ⟨_, hnh, hgh⟩ | ⟨_, hvh⟩ | ⟨hvg, _, _⟩
    · exact Or.inl ⟨hnf, hnh, D.precLe_trans hnf hng hnh hfg hgh⟩
    · exact Or.inr (Or.inl ⟨hnf, hvh⟩)
    · exact absurd hvg hng
  · rcases h₂ with ⟨hng, _, _⟩ | ⟨hng, _⟩ | ⟨_, hvh, _⟩
    · exact absurd hvg hng
    · exact absurd hvg hng
    · exact Or.inr (Or.inl ⟨hnf, hvh⟩)
  · rcases h₂ with ⟨hng, _, _⟩ | ⟨hng, _⟩ | ⟨_, hvh, hgh⟩
    · exact absurd hvg hng
    · exact absurd hvg hng
    · refine Or.inr (Or.inr ⟨hvf, hvh, ?_⟩)
      rcases hgh with hmin_h | hgt_gh | rfl
      · exact Or.inl hmin_h
      · rcases hfg with hmin_g | hgt_fg | rfl
        · exact absurd hgt_gh (hmin_g.2 h)
        · exact Or.inr (Or.inl (valGtAny_trans hgt_fg hgt_gh))
        · exact Or.inr (Or.inl hgt_gh)
      · exact hfg

private theorem extPrecGt_wf {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    Relation.Terminating (fun f g ↦ D.extPrecLe f g ∧ ¬ D.extPrecLe g f) := by
  have hval_acc : ∀ v, L.isValue v →
      Relation.SN (fun f g ↦ D.extPrecLe f g ∧ ¬ D.extPrecLe g f) v := by
    intro v hv
    obtain ⟨ι, hι⟩ := L.isValue_base hv
    have hwf := (D.valGt_wf ι).apply v
    induction hwf with
    | intro v _ ihv =>
      refine Relation.SN.intro fun w ⟨hvw, hnwv⟩ ↦ ?_
      rcases hvw with ⟨hnv, _, _⟩ | ⟨hnv, _⟩ | ⟨_, hvw_val, hcases⟩
      · exact absurd hv hnv
      · exact absurd hv hnv
      · rcases hcases with hmin_w | hgt_vw | rfl
        · -- `w` is minimal wrt `valGtAny`, so no symbol is strictly below `w`.
          refine Relation.SN.intro fun u ⟨hwu, hnuw⟩ ↦ ?_
          rcases hwu with ⟨hnw, _, _⟩ | ⟨hnw, _⟩ | ⟨_, hvu, _⟩
          · exact absurd hvw_val hnw
          · exact absurd hvw_val hnw
          · exact absurd (Or.inr (Or.inr ⟨hvu, hvw_val, Or.inl hmin_w⟩)) hnuw
        · obtain ⟨ι', hgt'⟩ := hgt_vw
          have hι_eq : ι' = ι := by
            have h1 := (D.valGt_isValue hgt').2.1
            have heq := h1.symm.trans hι
            injection heq
          subst hι_eq
          exact ihv w hgt' hvw_val (D.valGt_isValue hgt').2.2.2
        · exact absurd (extPrecLe_refl D v) hnwv
  rw [Relation.Terminating.iff_forall_sn]
  intro f
  by_cases hfv : L.isValue f
  · exact hval_acc f hfv
  · have hwf := D.precGt_wf.apply f
    induction hwf with
    | intro f _ ihf =>
      refine Relation.SN.intro fun g ⟨hfg, hngf⟩ ↦ ?_
      by_cases hgv : L.isValue g
      · exact hval_acc g hgv
      · rcases hfg with ⟨_, _, hple⟩ | ⟨_, hvg⟩ | ⟨hvf, _, _⟩
        · have hngle : ¬ D.precLe g f := fun hgf ↦ hngf (Or.inl ⟨hgv, hfv, hgf⟩)
          exact ihf g ⟨hfv, hgv, hple, hngle⟩ hgv
        · exact absurd hvg hgv
        · exact absurd hvf hfv

/-- The unconstrained `HORPOSystem` on collapsed types obtained from `D` by extending the
precedence with values (`main.tex:579-590`). -/
public def ConstrainedHORPOData.toHORPOSystem {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    HORPOSystem Sym Var where
  symType := eraseType ∘ L.symType
  varType := eraseType ∘ L.varType
  var_inhabited := L.var_inhabited_erased
  precLe := D.extPrecLe
  precLe_refl := extPrecLe_refl D
  precLe_trans := extPrecLe_trans
  precGt_wf := extPrecGt_wf D
  filter := D.filter
  filter_subset := fun f ↦ by simpa [arity_eraseType] using D.filter_subset f
  arity_bounded := fun f ↦ by
    by_cases hfv : L.isValue f
    · refine ⟨0, fun g ⟨hfg, _⟩ ↦ ?_⟩
      rcases hfg with ⟨hnf, _, _⟩ | ⟨hnf, _⟩ | ⟨_, hgv, _⟩
      · exact absurd hfv hnf
      · exact absurd hfv hnf
      · simp [arity_eraseType, L.arity_eq_zero_of_isValue hgv]
    · obtain ⟨B, hB⟩ := D.arity_bounded f hfv
      refine ⟨B, fun g ⟨hfg, hgf⟩ ↦ ?_⟩
      rcases hgf with ⟨hng, _, hple_gf⟩ | ⟨_, hvf⟩ | ⟨_, hvf, _⟩
      · rcases hfg with ⟨_, _, hple_fg⟩ | ⟨_, hvg⟩ | ⟨hvf, _, _⟩
        · simpa [arity_eraseType] using hB g hng hple_fg hple_gf
        · exact absurd hvg hng
        · exact absurd hvf hfv
      · exact absurd hvf hfv
      · exact absurd hvf hfv

/-- Symbol type map of `D.toHORPOSystem`. -/
@[simp] public theorem ConstrainedHORPOData.toHORPOSystem_symType {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    D.toHORPOSystem.symType = eraseType ∘ L.symType := by rfl

/-- Variable type map of `D.toHORPOSystem`. -/
@[simp] public theorem ConstrainedHORPOData.toHORPOSystem_varType {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    D.toHORPOSystem.varType = eraseType ∘ L.varType := by rfl

/-- Precedence relation of `D.toHORPOSystem`. -/
@[simp] public theorem ConstrainedHORPOData.toHORPOSystem_precLe {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    D.toHORPOSystem.precLe = D.extPrecLe := by rfl

/-- Filter map of `D.toHORPOSystem`. -/
@[simp] public theorem ConstrainedHORPOData.toHORPOSystem_filter {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    D.toHORPOSystem.filter = D.filter := by rfl

/-- Every non-value symbol is strictly greater than every value in `D.toHORPOSystem`. -/
public theorem ConstrainedHORPOData.extPrecGt_nonValue_value {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L} {f v : Sym}
    (hf : ¬ L.isValue f) (hv : L.isValue v) :
    D.toHORPOSystem.precGt f v := by
  refine ⟨Or.inr (Or.inl ⟨hf, hv⟩), fun hvf ↦ ?_⟩
  rcases hvf with ⟨hnv, _, _⟩ | ⟨hnv, _⟩ | ⟨_, hfv, _⟩
  · exact hnv hv
  · exact hnv hv
  · exact hf hfv

/-- Non-value precedence equivalence lifts to `D.toHORPOSystem.precEq`. -/
public theorem ConstrainedHORPOData.extPrecEq_of_nvPrecEq {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L} {f g : Sym}
    (h : D.nvPrecEq f g) :
    D.toHORPOSystem.precEq f g :=
  ⟨Or.inl ⟨h.1, h.2.1, h.2.2.1⟩, Or.inl ⟨h.2.1, h.1, h.2.2.2⟩⟩

/-- Strict non-value precedence lifts to `D.toHORPOSystem.precGt`. -/
public theorem ConstrainedHORPOData.extPrecGt_of_nvPrecGt {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L} {f g : Sym}
    (h : D.nvPrecGt f g) :
    D.toHORPOSystem.precGt f g := by
  refine ⟨Or.inl ⟨h.1, h.2.1, h.2.2.1⟩, fun hgf ↦ ?_⟩
  rcases hgf with ⟨_, _, hple⟩ | ⟨_, hvf⟩ | ⟨hvg, _, _⟩
  · exact h.2.2.2 hple
  · exact h.1 hvf
  · exact h.2.1 hvg

/-- Strict value ordering `v₁ ▸_ι v₂` lifts to `D.toHORPOSystem.precGt`. -/
public theorem ConstrainedHORPOData.extPrecGt_of_valGt {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L}
    {ι : Base} {v₁ v₂ : Sym} (h : D.valGt ι v₁ v₂) :
    D.toHORPOSystem.precGt v₁ v₂ := by
  have hv := D.valGt_isValue h
  refine ⟨Or.inr (Or.inr ⟨hv.1, hv.2.2.1, Or.inr (Or.inl ⟨ι, h⟩)⟩), fun h21 ↦ ?_⟩
  rcases h21 with ⟨hnv, _, _⟩ | ⟨hnv, _⟩ | ⟨_, _, hcases⟩
  · exact hnv hv.2.2.1
  · exact hnv hv.2.2.1
  · rcases hcases with hmin₁ | ⟨ι', hgt'⟩ | heq
    · exact hmin₁.2 v₂ ⟨ι, h⟩
    · have hι : ι' = ι := by
        have heq_ty := (D.valGt_isValue hgt').2.1.symm.trans hv.2.2.2
        injection heq_ty
      subst hι
      exact D.valGt_irrefl (D.valGt_trans h hgt')
    · subst heq
      exact D.valGt_irrefl h

/-- Weak value ordering `v₁ ≥_ι v₂` lifts to `precGt` or `precEq` in `D.toHORPOSystem`. -/
public theorem ConstrainedHORPOData.extPrec_of_valGe {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L}
    {ι : Base} {v₁ v₂ : Sym}
    (hv₁ : L.isValue v₁) (hty₁ : L.symType v₁ = .base ι)
    (hv₂ : L.isValue v₂) (hty₂ : L.symType v₂ = .base ι)
    (h : D.valGe ι v₁ v₂) :
    D.toHORPOSystem.precGt v₁ v₂ ∨ D.toHORPOSystem.precEq v₁ v₂ := by
  rcases D.valGe_compat hv₁ hty₁ hv₂ hty₂ h with hgt | rfl | ⟨hmin₁, hmin₂⟩
  · exact Or.inl (D.extPrecGt_of_valGt hgt)
  · exact Or.inr (D.toHORPOSystem.precEq_refl v₁)
  · have hm₁ : D.IsMinimalVal v₁ := by
      refine ⟨hv₁, fun w ⟨ι', hgt'⟩ ↦ ?_⟩
      have hι : ι' = ι := by
        have heq := (D.valGt_isValue hgt').2.1.symm.trans hty₁
        injection heq
      subst hι
      exact hmin₁ w hgt'
    have hm₂ : D.IsMinimalVal v₂ := by
      refine ⟨hv₂, fun w ⟨ι', hgt'⟩ ↦ ?_⟩
      have hι : ι' = ι := by
        have heq := (D.valGt_isValue hgt').2.1.symm.trans hty₂
        injection heq
      subst hι
      exact hmin₂ w hgt'
    exact Or.inr ⟨Or.inr (Or.inr ⟨hv₁, hv₂, Or.inl hm₂⟩),
      Or.inr (Or.inr ⟨hv₂, hv₁, Or.inl hm₁⟩)⟩

/-- Calculation reduction is contained in the unconstrained weak ordering (`→_κ ⊆ ⊒`,
required by Definition 1, `main.tex:110`). -/
public theorem calcStep_sub_ge {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L)
    {s t : RawTerm Sym Var} {τ : SimpleType Base}
    (hs : HasType L.symType L.varType s τ) (hstep : CalcStep L s t) :
    Ge D.toHORPOSystem s t := by
  induction hstep generalizing τ with
  | @root f vs hth hnv hfa =>
    have ht : HasType L.symType L.varType (.sym (L.evalTheory f vs)) τ :=
      (CalcStep.root hth hnv hfa).hasType hs
    have hval := (L.evalTheory_spec hth hnv hfa).1
    have hpgt : D.toHORPOSystem.precGt f (L.evalTheory f vs) :=
      D.extPrecGt_nonValue_value hnv hval
    have hlen : (vs.map (RawTerm.sym (Var := Var))).length =
        arity (D.toHORPOSystem.symType f) := by
      change (vs.map (RawTerm.sym (Var := Var))).length = arity (eraseType (L.symType f))
      rw [List.length_map, arity_eraseType, ← length_argTypes]
      exact hfa.length_eq
    have htail : ∀ j, (vs.map (RawTerm.sym (Var := Var))).length ≤ j →
        j < arity (D.toHORPOSystem.symType f) → j ∈ D.toHORPOSystem.filter f := by
      intro j hj1 hj2; omega
    have hrpo : Rpo D.toHORPOSystem (applyList (.sym f) (vs.map .sym))
        (applyList (.sym (L.evalTheory f vs)) []) :=
      .rpo_copy hs.erase ht.erase htail hpgt (fun i hi _ ↦ by simp at hi)
    exact .ge_gt (.gt_rpo hs.erase ht.erase hrpo)
  | appLeft _ ih =>
    cases hs with
    | app hs₁ hs₂ =>
      exact Ge.app_mono hs₁.erase hs₂.erase (ih hs₁) (Ge.refl D.toHORPOSystem hs₂.erase)
  | appRight _ ih =>
    cases hs with
    | app hs₁ hs₂ =>
      exact Ge.app_mono hs₁.erase hs₂.erase (Ge.refl D.toHORPOSystem hs₁.erase) (ih hs₂)

/-! ### Section 3.2: Constrained HORPO relations (`main.tex:521-575`) -/

/-- Logical entailment `φ ⊩ s ≥_ι t` on theory terms of sort `ι` (`main.tex:530`). -/
@[expose] public def EntailsValGe {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L)
    (φ : RawTerm Sym Var) (ι : Base) (s t : RawTerm Sym Var) : Prop :=
  ∀ γ, L.Respects φ γ →
    (∀ x ∈ termVars s ∪ termVars t, L.IsGroundTheoryTerm (γ x)) →
    ∀ v₁ v₂, L.calcNF (subst γ s) = .sym v₁ → L.calcNF (subst γ t) = .sym v₂ →
      D.valGe ι v₁ v₂

/-- Strict logical entailment `φ ⊩ s ▸_ι t` on theory terms of sort `ι` (`main.tex:547`). -/
@[expose] public def EntailsValGt {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L)
    (φ : RawTerm Sym Var) (ι : Base) (s t : RawTerm Sym Var) : Prop :=
  ∀ γ, L.Respects φ γ →
    (∀ x ∈ termVars s ∪ termVars t, L.IsGroundTheoryTerm (γ x)) →
    ∀ v₁ v₂, L.calcNF (subst γ s) = .sym v₁ → L.calcNF (subst γ t) = .sym v₂ →
      D.valGt ι v₁ v₂

/-- Mutually recursive constrained HORPO relations `succeq_φ^L`, `succ_φ^L`, and
`succsucc_φ^L` (`main.tex:521-575`), incorporating the repairs documented in
`README.md` (`{n, …, m - 1} ⊆ π(f)` on `rpo`, `0 ≤ i ≤ m` with `rpo` in `rpo_appl`,
`t = x t₁ ⋯ tₙ` in `ge_mono`, and the generalization `sᵢ succeq_φ^L t` in `rpo_select`). -/
inductive ConstrainedDecRel {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L)
    (φ : RawTerm Sym Var) (Lset : Set Var) :
    DecKind → RawTerm Sym Var → RawTerm Sym Var → Prop where
  /-- `succeq`Theory (`main.tex:528-530`). -/
  | ge_theory {s t : RawTerm Sym Var} {ι : Base} :
      L.IsTheoryTerm s →
      L.IsTheoryTerm t →
      HasType L.symType L.varType s (.base ι) →
      HasType L.symType L.varType t (.base ι) →
      termVars s ∪ termVars t ⊆ Lset →
      EntailsValGe D φ ι s t →
      ConstrainedDecRel D φ Lset .ge s t
  /-- `succeq`Eq (`main.tex:531`). -/
  | ge_eq {s t : RawTerm Sym Var} {τs τt : SimpleType Base} :
      HasType L.symType L.varType s τs →
      HasType L.symType L.varType t τt →
      eraseType τs = eraseType τt →
      L.calcNF s = L.calcNF t →
      ConstrainedDecRel D φ Lset .ge s t
  /-- `succeq`Mono (`main.tex:532-533`). -/
  | ge_mono {x : Var} {ss ts : List (RawTerm Sym Var)} {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.var x) ss) →
      HasType L.symType L.varType (applyList (.var x) ss) τs →
      HasType L.symType L.varType (applyList (.var x) ts) τt →
      eraseType τs = eraseType τt →
      (hLen : ss.length = ts.length) →
      (∀ (i : ℕ) (hi : i < ss.length),
        ConstrainedDecRel D φ Lset .ge ss[i] (ts[i]'(hLen ▸ hi))) →
      ConstrainedDecRel D φ Lset .ge (applyList (.var x) ss) (applyList (.var x) ts)
  /-- `succeq`Args (`main.tex:534-538`). -/
  | ge_args {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      HasType L.symType L.varType (applyList (.sym g) ts) τt →
      eraseType (L.symType f) = eraseType (L.symType g) →
      eraseType τs = eraseType τt →
      D.nvPrecEq f g →
      D.filter f = D.filter g →
      (hLen : ss.length = ts.length) →
      (∀ (i : ℕ) (hi : i < ss.length), i ∈ D.filter f →
        ConstrainedDecRel D φ Lset .ge ss[i] (ts[i]'(hLen ▸ hi))) →
      ConstrainedDecRel D φ Lset .ge (applyList (.sym f) ss) (applyList (.sym g) ts)
  /-- `succeq`Greater (`main.tex:539`). -/
  | ge_greater {s t : RawTerm Sym Var} :
      ConstrainedDecRel D φ Lset .gt s t →
      ConstrainedDecRel D φ Lset .ge s t
  /-- `succ`Theory (`main.tex:545-547`). -/
  | gt_theory {s t : RawTerm Sym Var} {ι : Base} :
      L.IsTheoryTerm s →
      L.IsTheoryTerm t →
      HasType L.symType L.varType s (.base ι) →
      HasType L.symType L.varType t (.base ι) →
      termVars s ∪ termVars t ⊆ Lset →
      EntailsValGt D φ ι s t →
      ConstrainedDecRel D φ Lset .gt s t
  /-- `succ`Args (`main.tex:548-553`). -/
  | gt_args {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      HasType L.symType L.varType (applyList (.sym g) ts) τt →
      eraseType (L.symType f) = eraseType (L.symType g) →
      eraseType τs = eraseType τt →
      D.nvPrecEq f g →
      D.filter f = D.filter g →
      (hLen : ss.length = ts.length) →
      (∀ (j : ℕ) (hj : j < ss.length), j ∈ D.filter f →
        ConstrainedDecRel D φ Lset .ge ss[j] (ts[j]'(hLen ▸ hj))) →
      ∀ (i : ℕ) (hi : i < ss.length), i ∈ D.filter f →
        ConstrainedDecRel D φ Lset .gt ss[i] (ts[i]'(hLen ▸ hi)) →
      ConstrainedDecRel D φ Lset .gt (applyList (.sym f) ss) (applyList (.sym g) ts)
  /-- `succ`Rpo (`main.tex:554`). -/
  | gt_rpo {s t : RawTerm Sym Var} {τs τt : SimpleType Base} :
      HasType L.symType L.varType s τs →
      HasType L.symType L.varType t τt →
      eraseType τs = eraseType τt →
      ConstrainedDecRel D φ Lset .rpo s t →
      ConstrainedDecRel D φ Lset .gt s t
  /-- `rpo`Select (`main.tex:561`, generalized to `succeq_φ^L` matching `(Rpo-select)`). -/
  | rpo_select {f : Sym} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
      {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      HasType L.symType L.varType t τt →
      (∀ j, ss.length ≤ j → j < arity (L.symType f) → j ∈ D.filter f) →
      ∀ (i : ℕ) (hi : i < ss.length), i ∈ D.filter f →
        ConstrainedDecRel D φ Lset .ge ss[i] t →
        ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) t
  /-- `rpo`Appl (`main.tex:562`, repaired to `0 ≤ i ≤ m` with `rpo`). -/
  | rpo_appl {f : Sym} {ss : List (RawTerm Sym Var)} {t₀ : RawTerm Sym Var}
      {ts : List (RawTerm Sym Var)} {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      HasType L.symType L.varType (applyList t₀ ts) τt →
      (∀ j, ss.length ≤ j → j < arity (L.symType f) → j ∈ D.filter f) →
      ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) t₀ →
      (∀ (i : ℕ) (hi : i < ts.length),
        ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) ts[i]) →
      ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) (applyList t₀ ts)
  /-- `rpo`Copy (`main.tex:563-564`). -/
  | rpo_copy {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      HasType L.symType L.varType (applyList (.sym g) ts) τt →
      (∀ j, ss.length ≤ j → j < arity (L.symType f) → j ∈ D.filter f) →
      D.nvPrecGt f g →
      (∀ (i : ℕ) (hi : i < ts.length), i ∈ D.filter g →
        ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) ts[i]) →
      ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) (applyList (.sym g) ts)
  /-- `rpo`Lex (`main.tex:565-573`). -/
  | rpo_lex {f g : Sym} {ss ts : List (RawTerm Sym Var)} {τs τt : SimpleType Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      HasType L.symType L.varType (applyList (.sym g) ts) τt →
      (∀ j, ss.length ≤ j → j < arity (L.symType f) → j ∈ D.filter f) →
      D.nvPrecEq f g →
      ∀ (i : ℕ) (his : i < ss.length) (hit : i < ts.length),
        i ∈ D.filter f →
        i ∈ D.filter g →
        (∀ j ≤ i, j ∈ D.filter f ↔ j ∈ D.filter g) →
        (∀ (j : ℕ) (hjs : j < ss.length) (hjt : j < ts.length),
          j < i → j ∈ D.filter f → ConstrainedDecRel D φ Lset .ge ss[j] ts[j]) →
        ConstrainedDecRel D φ Lset .gt ss[i] ts[i] →
        (∀ (j : ℕ) (hjt : j < ts.length),
          i < j → j ∈ D.filter g →
          ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) ts[j]) →
        ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) (applyList (.sym g) ts)
  /-- `rpo`Th (`main.tex:574`). -/
  | rpo_th {f : Sym} {ss : List (RawTerm Sym Var)} {t : RawTerm Sym Var}
      {τs : SimpleType Base} {ι : Base} :
      ¬ L.IsTheoryTerm (applyList (.sym f) ss) →
      HasType L.symType L.varType (applyList (.sym f) ss) τs →
      (∀ j, ss.length ≤ j → j < arity (L.symType f) → j ∈ D.filter f) →
      L.IsTheoryTerm t →
      HasType L.symType L.varType t (.base ι) →
      termVars t ⊆ Lset →
      ConstrainedDecRel D φ Lset .rpo (applyList (.sym f) ss) t

/-- Weak constrained HORPO relation `s succeq_φ^L t` (`main.tex:525-540`). -/
public abbrev ConstrainedGe {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) : ConstrainedRel Sym Var :=
  fun s t φ Lset ↦ ConstrainedDecRel D φ Lset .ge s t

/-- Strict constrained HORPO relation `s succ_φ^L t` (`main.tex:542-555`). -/
public abbrev ConstrainedGt {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) : ConstrainedRel Sym Var :=
  fun s t φ Lset ↦ ConstrainedDecRel D φ Lset .gt s t

/-- Auxiliary constrained recursive path relation `s succsucc_φ^L t` (`main.tex:557-575`). -/
public abbrev ConstrainedRpo {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) : ConstrainedRel Sym Var :=
  fun s t φ Lset ↦ ConstrainedDecRel D φ Lset .rpo s t

/-- Same-type restriction of `ConstrainedGe` matching Definition 1 (`main.tex:97`). -/
@[expose] public def ConstrainedGeSameType {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) : ConstrainedRel Sym Var :=
  fun s t φ Lset ↦
    (∃ τ, HasType L.symType L.varType s τ ∧ HasType L.symType L.varType t τ) ∧
    ConstrainedGe D s t φ Lset

/-- Same-type restriction of `ConstrainedGt` matching Definition 1 (`main.tex:97`). -/
@[expose] public def ConstrainedGtSameType {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) : ConstrainedRel Sym Var :=
  fun s t φ Lset ↦
    (∃ τ, HasType L.symType L.varType s τ ∧ HasType L.symType L.varType t τ) ∧
    ConstrainedGt D s t φ Lset

/-! ### Helper lemmas for Coverage (Lemma 9, `main.tex:592-665`) -/

/-- Every argument of a `CalcStep`-normal spine application is itself `CalcStep`-normal. -/
private theorem normal_args_of_normal_applyList {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {h : RawTerm Sym Var} {args : List (RawTerm Sym Var)}
    (hnorm : Relation.Normal (CalcStep L) (applyList h args)) :
    ∀ a ∈ args, Relation.Normal (CalcStep L) a := by
  induction args using List.reverseRecOn with
  | nil => intro a ha; simp at ha
  | append_singleton xs a ih =>
    rw [applyList_concat] at hnorm
    have hxs : Relation.Normal (CalcStep L) (applyList h xs) := fun ⟨u, hu⟩ ↦
      hnorm ⟨.app u a, .appLeft hu⟩
    have ha : Relation.Normal (CalcStep L) a := fun ⟨u, hu⟩ ↦
      hnorm ⟨.app (applyList h xs) u, .appRight hu⟩
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ih hxs b hb
    · exact ha

/-- Pointwise `ReflTransGen (CalcStep L)` from `xs.map (subst γ)` to normalized substituted
arguments. -/
private theorem calcStep_rtc_map_subst_calcNF {Base : Type u} {Sym : Type v} {Var : Type w}
    (L : LCSTRS Base Sym Var) (γ : Var → RawTerm Sym Var) (xs : List (RawTerm Sym Var)) :
    List.Forall₂ (Relation.ReflTransGen (CalcStep L)) (xs.map (subst γ))
      (xs.map fun u ↦ L.calcNF (subst γ u)) := by
  induction xs with
  | nil => exact .nil
  | cons a tl ih => exact .cons (L.calcNF_spec (subst γ a)).1 ih

/-- Base-sort typing of a symbol lifted to the erased `HORPOSystem`. -/
private theorem hasType_sym_base_erased {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L} {v : Sym} {ι : Base}
    (hty : L.symType v = .base ι) :
    HasType D.toHORPOSystem.symType D.toHORPOSystem.varType (.sym v) (.base PUnit.unit) := by
  have h : HasType L.symType L.varType (.sym v) (.base ι) := hty ▸ .sym v
  exact h.erase

/-- Normalizing a non-theory symbol-headed term `f s₁ ⋯ sₙ` under a substitution `γ`
preserves its head symbol `f` and distributes `calcNF` over the arguments
(`main.tex:619-620`). -/
private theorem calcNF_subst_nonTheory_sym {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {f : Sym} {ss : List (RawTerm Sym Var)} {τ : SimpleType Base}
    {γ : Var → RawTerm Sym Var}
    (hnt : ¬ L.IsTheoryTerm (applyList (.sym f) ss))
    (hs : HasType L.symType L.varType (applyList (.sym f) ss) τ)
    (hγ : L.WellTypedSubst γ) :
    ¬ L.isValue f ∧
    L.calcNF (subst γ (applyList (.sym f) ss)) =
      applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u)) := by
  have hnf_val : ¬ L.isValue f := by
    intro hfv
    obtain ⟨har, _⟩ := hasType_applyList_arg hs (.sym f)
    have har0 := L.arity_eq_zero_of_isValue hfv
    have hlen0 : ss.length = 0 := by omega
    have hnil : ss = [] := List.eq_nil_of_length_eq_zero hlen0
    subst hnil
    exact hnt (L.isValue_imp_isTheory hfv)
  refine ⟨hnf_val, ?_⟩
  let args_nf : List (RawTerm Sym Var) := ss.map fun u ↦ L.calcNF (subst γ u)
  have hrtc : Relation.ReflTransGen (CalcStep L) (subst γ (applyList (.sym f) ss))
      (applyList (.sym f) args_nf) := by
    rw [subst_applyList]
    exact calcStep_rtc_applyList .refl (calcStep_rtc_map_subst_calcNF L γ ss)
  have hty_nf : HasType L.symType L.varType (applyList (.sym f) args_nf) τ :=
    calcStep_rtc_hasType hrtc (hs.subst hγ)
  have hnt_nf : ¬ L.IsTheoryTerm (applyList (.sym f) args_nf) := by
    rw [← calcStep_rtc_isTheoryTerm_iff hrtc]
    exact L.not_isTheoryTerm_subst hnt
  have hnorm_args : ∀ w ∈ args_nf, Relation.Normal (CalcStep L) w := by
    intro w hw
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    exact (L.calcNF_spec _).2
  rw [L.calcNF_eq_of_rtc hrtc]
  rcases calcNF_applyList_normal_args_cases (Or.inr ⟨f, rfl⟩) hty_nf hnorm_args with heq | hval
  · exact heq
  · obtain ⟨f', vs, _, hth, hnv, _, hfa, _, hnf_eq⟩ := hval
    have hth_nf : L.IsTheoryTerm (L.calcNF (applyList (.sym f) args_nf)) := by
      rw [hnf_eq]
      exact L.isValue_imp_isTheory (L.evalTheory_spec hth hnv hfa).1
    exact absurd (L.calcNF_isTheoryTerm_iff.mp hth_nf) hnt_nf

/-- Normalizing a symbol-headed term `g t₁ ⋯ tₘ` under a substitution `γ` either distributes
`calcNF` over the arguments or evaluates to a value `v` of the same base sort
(`main.tex:621-623`). -/
private theorem calcNF_subst_sym_cases {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {g : Sym} {ts : List (RawTerm Sym Var)} {τ : SimpleType Base}
    {γ : Var → RawTerm Sym Var}
    (ht : HasType L.symType L.varType (applyList (.sym g) ts) τ)
    (hγ : L.WellTypedSubst γ) :
    L.calcNF (subst γ (applyList (.sym g) ts)) =
      applyList (.sym g) (ts.map fun u ↦ L.calcNF (subst γ u)) ∨
    ∃ v : Sym, L.isValue v ∧ L.symType v = τ ∧
      L.calcNF (subst γ (applyList (.sym g) ts)) = .sym v := by
  let args_nf : List (RawTerm Sym Var) := ts.map fun u ↦ L.calcNF (subst γ u)
  have hrtc : Relation.ReflTransGen (CalcStep L) (subst γ (applyList (.sym g) ts))
      (applyList (.sym g) args_nf) := by
    rw [subst_applyList]
    exact calcStep_rtc_applyList .refl (calcStep_rtc_map_subst_calcNF L γ ts)
  have hty_nf : HasType L.symType L.varType (applyList (.sym g) args_nf) τ :=
    calcStep_rtc_hasType hrtc (ht.subst hγ)
  have hnorm_args : ∀ w ∈ args_nf, Relation.Normal (CalcStep L) w := by
    intro w hw
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
    exact (L.calcNF_spec _).2
  rw [L.calcNF_eq_of_rtc hrtc]
  rcases calcNF_applyList_normal_args_cases (Or.inr ⟨g, rfl⟩) hty_nf hnorm_args with heq | hval
  · exact Or.inl heq
  · obtain ⟨f', vs, _, hth, hnv, _, hfa, hτ, hnf_eq⟩ := hval
    have heval := L.evalTheory_spec hth hnv hfa
    exact Or.inr ⟨L.evalTheory f' vs, heval.1, heval.2.trans hτ.symm, hnf_eq⟩

/-- Minimal-index witness for `rpo_lex` coverage (`main.tex:659-660`): given an index `i`
with weak decreases before `i` and a strict decrease at `i`, there exists a smallest
regarded index `i' ≤ i` with a strict decrease and equivalences strictly before `i'`. -/
private theorem exists_min_strict_index {Sym : Type v} {Var : Type w}
    {S : HORPOSystem Sym Var} {π : Finset ℕ} {ss ts : List (RawTerm Sym Var)}
    {i : ℕ} (his : i < ss.length) (hit : i < ts.length) (hmem : i ∈ π)
    (hge : ∀ (j : ℕ) (hjs : j < ss.length) (hjt : j < ts.length),
      j < i → j ∈ π → Ge S ss[j] ts[j])
    (hgt : Gt S ss[i] ts[i]) :
    ∃ (i' : ℕ), i' ≤ i ∧
      ∃ (his' : i' < ss.length) (hit' : i' < ts.length),
      i' ∈ π ∧
      (∀ (j : ℕ) (hjs : j < ss.length) (hjt : j < ts.length),
        j < i' → j ∈ π → EqRel S ss[j] ts[j]) ∧
      Gt S ss[i'] ts[i'] := by
  classical
  let P : ℕ → Prop := fun k ↦
    ∃ (hks : k < ss.length) (hkt : k < ts.length), k ∈ π ∧ Gt S ss[k] ts[k]
  have hex : ∃ k, P k := ⟨i, his, hit, hmem, hgt⟩
  let i' := Nat.find hex
  have hspec : P i' := Nat.find_spec hex
  have hii : i' ≤ i := Nat.find_min' hex ⟨his, hit, hmem, hgt⟩
  obtain ⟨his', hit', hmem', hgt'⟩ := hspec
  refine ⟨i', hii, his', hit', hmem', fun j hjs hjt hji hmemj ↦ ?_, hgt'⟩
  have hji_i : j < i := lt_of_lt_of_le hji hii
  have hgej := hge j hjs hjt hji_i hmemj
  cases hgej with
  | ge_eq heqj => exact heqj
  | ge_gt hgtj => exact absurd ⟨hjs, hjt, hmemj, hgtj⟩ (Nat.find_min hex hji)

/-- Helper: when a non-theory symbol-headed term `f s₁ ⋯ sₙ` has base type structure,
`{n, …, arity f - 1} ⊆ π(f)` holds vacuously, so `f s₁ ⋯ sₙ ⊐ v` for any value `v`. -/
private theorem gt_of_nonValue_base_value {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L}
    {f v : Sym} {ss : List (RawTerm Sym Var)}
    (hnf : ¬ L.isValue f) (hv : L.isValue v)
    (hs : HasType D.toHORPOSystem.symType D.toHORPOSystem.varType
      (applyList (.sym f) ss) (.base PUnit.unit))
    (ht : HasType D.toHORPOSystem.symType D.toHORPOSystem.varType
      (.sym v) (.base PUnit.unit)) :
    Gt D.toHORPOSystem (applyList (.sym f) ss) (.sym v) := by
  obtain ⟨har, _⟩ := hasType_applyList_arg hs (.sym f)
  simp only [arity_base, add_zero] at har
  have htail : ∀ j, ss.length ≤ j → j < arity (D.toHORPOSystem.symType f) →
      j ∈ D.toHORPOSystem.filter f := by
    intro j hj1 hj2; omega
  have hrpo : Rpo D.toHORPOSystem (applyList (.sym f) ss) (applyList (.sym v) []) :=
    .rpo_copy hs ht htail (D.extPrecGt_nonValue_value hnf hv) (fun i hi _ ↦ by simp at hi)
  exact .gt_rpo hs ht hrpo

/-! ### Lemma 9 (`main.tex:592-600`): Coverage Lemma -/

/-- Lemma 9 (`main.tex:592-600`, Coverage Lemma): for any substitution `γ` respecting `φ`
and mapping all variables in `Lset` to ground theory terms, the unconstrained relations
`(⊒, ⊐, ⊐⊐)` of `D.toHORPOSystem` cover `(succeq_φ^L, succ_φ^L, succsucc_φ^L)`. -/
public theorem constrained_coverage {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} {D : ConstrainedHORPOData L}
    {φ : RawTerm Sym Var} {Lset : Set Var} {k : DecKind} {s t : RawTerm Sym Var}
    (h : ConstrainedDecRel D φ Lset k s t)
    {γ : Var → RawTerm Sym Var}
    (hresp : L.Respects φ γ)
    (hL : ∀ x ∈ Lset, L.IsGroundTheoryTerm (γ x)) :
    DecRel D.toHORPOSystem k (L.calcNF (subst γ s)) (L.calcNF (subst γ t)) := by
  let S := D.toHORPOSystem
  have hγ : L.WellTypedSubst γ := hresp.1
  induction h with
  | @ge_theory s t ι hths htht hs ht hsub hent =>
    have hgr_s := L.isGroundTheoryTerm_subst hths (fun x hx ↦ hL x (hsub (Or.inl hx)))
    have hgr_t := L.isGroundTheoryTerm_subst htht (fun x hx ↦ hL x (hsub (Or.inr hx)))
    obtain ⟨v₁, hv₁, hty₁, hnf₁⟩ := calcNF_ground_theory_isValue hgr_s.1 hgr_s.2 (hs.subst hγ)
    obtain ⟨v₂, hv₂, hty₂, hnf₂⟩ := calcNF_ground_theory_isValue hgr_t.1 hgr_t.2 (ht.subst hγ)
    have hge_v : D.valGe ι v₁ v₂ :=
      hent γ hresp (fun x hx ↦ hL x (hsub hx)) v₁ v₂ hnf₁ hnf₂
    rw [hnf₁, hnf₂]
    have hty₁' : HasType S.symType S.varType (applyList (.sym v₁) []) (.base PUnit.unit) :=
      hasType_sym_base_erased (D := D) hty₁
    have hty₂' : HasType S.symType S.varType (applyList (.sym v₂) []) (.base PUnit.unit) :=
      hasType_sym_base_erased (D := D) hty₂
    rcases D.extPrec_of_valGe hv₁ hty₁ hv₂ hty₂ hge_v with hpgt | hpeq
    · have htail : ∀ j, ([] : List (RawTerm Sym Var)).length ≤ j →
          j < arity (S.symType v₁) → j ∈ S.filter v₁ := by
        intro j _ hj2
        simp [S, ConstrainedHORPOData.toHORPOSystem, arity_eraseType,
          L.arity_eq_zero_of_isValue hv₁] at hj2
      exact .ge_gt (.gt_rpo hty₁' hty₂' (.rpo_copy hty₁' hty₂' htail hpgt
        (fun i hi _ ↦ by simp at hi)))
    · have hty_eq : S.symType v₁ = S.symType v₂ := by
        simp [S, ConstrainedHORPOData.toHORPOSystem, hty₁, hty₂]
      have hfilt_eq : S.filter v₁ = S.filter v₂ := by
        have h1 := D.filter_theory v₁ (L.isValue_imp_isTheory hv₁)
        have h2 := D.filter_theory v₂ (L.isValue_imp_isTheory hv₂)
        simp [S, ConstrainedHORPOData.toHORPOSystem, h1, h2,
          L.arity_eq_zero_of_isValue hv₁, L.arity_eq_zero_of_isValue hv₂]
      exact .ge_eq (.args hty₁' hty₂' hty_eq hpeq hfilt_eq rfl (fun i hi _ ↦ by simp at hi))
  | @ge_eq s t τs _ hs _ _ heq_nf =>
    rw [← L.calcNF_subst_congr heq_nf]
    exact Ge.refl S (L.calcNF_hasType (hs.subst hγ)).erase
  | @ge_mono x ss ts τs τt hnt hs ht hτeq hLen _ ih =>
    -- Write `calcNF (γ x) = applyList h_atom ws`.
    let gx_nf := L.calcNF (γ x)
    have hgx_norm : Relation.Normal (CalcStep L) gx_nf := (L.calcNF_spec (γ x)).2
    have hgx_ty : HasType L.symType L.varType gx_nf (L.varType x) := L.calcNF_hasType (hγ x)
    let ss_nf := ss.map fun u ↦ L.calcNF (subst γ u)
    let ts_nf := ts.map fun u ↦ L.calcNF (subst γ u)
    have hrtc_s : Relation.ReflTransGen (CalcStep L) (subst γ (applyList (.var x) ss))
        (applyList gx_nf ss_nf) := by
      rw [subst_applyList]
      exact calcStep_rtc_applyList (L.calcNF_spec (γ x)).1 (calcStep_rtc_map_subst_calcNF L γ ss)
    have hrtc_t : Relation.ReflTransGen (CalcStep L) (subst γ (applyList (.var x) ts))
        (applyList gx_nf ts_nf) := by
      rw [subst_applyList]
      exact calcStep_rtc_applyList (L.calcNF_spec (γ x)).1 (calcStep_rtc_map_subst_calcNF L γ ts)
    rw [L.calcNF_eq_of_rtc hrtc_s, L.calcNF_eq_of_rtc hrtc_t]
    rcases eq_applyList_var_or_sym gx_nf with ⟨y, ws, hgx_eq⟩ | ⟨f, ws, hgx_eq⟩
    · -- Head of `γ(x)↓_κ` is a variable `y`: neither `sγ` nor `tγ` contracts at root.
      have hws_norm : ∀ w ∈ ws, Relation.Normal (CalcStep L) w :=
        normal_args_of_normal_applyList (hgx_eq ▸ hgx_norm)
      have hs_ty' : HasType L.symType L.varType (applyList (.var y) (ws ++ ss_nf)) τs := by
        rw [applyList_append, ← hgx_eq]
        exact calcStep_rtc_hasType hrtc_s (hs.subst hγ)
      have ht_ty' : HasType L.symType L.varType (applyList (.var y) (ws ++ ts_nf)) τt := by
        rw [applyList_append, ← hgx_eq]
        exact calcStep_rtc_hasType hrtc_t (ht.subst hγ)
      have hnorm_ws_s : ∀ w ∈ ws ++ ss_nf, Relation.Normal (CalcStep L) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hws_norm w hw
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact (L.calcNF_spec _).2
      have hnorm_ws_t : ∀ w ∈ ws ++ ts_nf, Relation.Normal (CalcStep L) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hws_norm w hw
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact (L.calcNF_spec _).2
      have hnf_s : L.calcNF (applyList gx_nf ss_nf) = applyList (.var y) (ws ++ ss_nf) := by
        rw [hgx_eq, ← applyList_append]
        rcases calcNF_applyList_normal_args_cases (Or.inl ⟨y, rfl⟩) hs_ty' hnorm_ws_s with
          heq | ⟨f', _, hcon, _, _, _, _, _, _⟩
        · exact heq
        · cases hcon
      have hnf_t : L.calcNF (applyList gx_nf ts_nf) = applyList (.var y) (ws ++ ts_nf) := by
        rw [hgx_eq, ← applyList_append]
        rcases calcNF_applyList_normal_args_cases (Or.inl ⟨y, rfl⟩) ht_ty' hnorm_ws_t with
          heq | ⟨f', _, hcon, _, _, _, _, _, _⟩
        · exact heq
        · cases hcon
      rw [hnf_s, hnf_t]
      have hLen' : (ws ++ ss_nf).length = (ws ++ ts_nf).length := by simp [ss_nf, ts_nf, hLen]
      have hge_all : ∀ (j : ℕ) (hj : j < (ws ++ ss_nf).length),
          Ge S (ws ++ ss_nf)[j] ((ws ++ ts_nf)[j]'(hLen' ▸ hj)) := by
        intro j hj
        by_cases hlt : j < ws.length
        · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
          obtain ⟨_, harg⟩ := hasType_applyList_arg (hgx_eq ▸ hgx_ty) (.var y)
          obtain ⟨_, hty_j⟩ := harg j hlt
          exact Ge.refl S hty_j.erase
        · have hge_w : ws.length ≤ j := Nat.le_of_not_lt hlt
          have hsub : j - ws.length < ss.length := by
            simp only [List.length_append, List.length_map, ss_nf] at hj; omega
          have h1 : (ws ++ ss_nf)[j] = L.calcNF (subst γ ss[j - ws.length]) := by
            rw [List.getElem_append_right hge_w]; simp [ss_nf]
          have h2 : (ws ++ ts_nf)[j]'(hLen' ▸ hj) =
              L.calcNF (subst γ (ts[j - ws.length]'(hLen ▸ hsub))) := by
            rw [List.getElem_append_right hge_w]; simp [ts_nf]
          rw [h1, h2]
          exact ih (j - ws.length) hsub
      classical
      by_cases hex_gt : ∃ (i : ℕ) (hi : i < (ws ++ ss_nf).length),
          Gt S (ws ++ ss_nf)[i] ((ws ++ ts_nf)[i]'(hLen' ▸ hi))
      · obtain ⟨i, hi, hgti⟩ := hex_gt
        exact .ge_gt (.gt_mono hs_ty'.erase (hτeq ▸ ht_ty'.erase) hLen' hge_all i hi hgti)
      · refine .ge_eq (.mono hs_ty'.erase (hτeq ▸ ht_ty'.erase) hLen' fun j hj ↦ ?_)
        cases hge_all j hj with
        | ge_eq heq => exact heq
        | ge_gt hgt => exact absurd ⟨j, hj, hgt⟩ hex_gt
    · -- Head of `γ(x)↓_κ` is a function symbol `f`.
      have hws_norm : ∀ w ∈ ws, Relation.Normal (CalcStep L) w :=
        normal_args_of_normal_applyList (hgx_eq ▸ hgx_norm)
      have hs_ty' : HasType L.symType L.varType (applyList (.sym f) (ws ++ ss_nf)) τs := by
        rw [applyList_append, ← hgx_eq]
        exact calcStep_rtc_hasType hrtc_s (hs.subst hγ)
      have ht_ty' : HasType L.symType L.varType (applyList (.sym f) (ws ++ ts_nf)) τt := by
        rw [applyList_append, ← hgx_eq]
        exact calcStep_rtc_hasType hrtc_t (ht.subst hγ)
      have hnt_s' : ¬ L.IsTheoryTerm (applyList (.sym f) (ws ++ ss_nf)) := by
        rw [applyList_append, ← hgx_eq, ← calcStep_rtc_isTheoryTerm_iff hrtc_s]
        exact L.not_isTheoryTerm_subst hnt
      have hnorm_ws_s : ∀ w ∈ ws ++ ss_nf, Relation.Normal (CalcStep L) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hws_norm w hw
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact (L.calcNF_spec _).2
      have hnorm_ws_t : ∀ w ∈ ws ++ ts_nf, Relation.Normal (CalcStep L) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hws_norm w hw
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact (L.calcNF_spec _).2
      have hnf_s : L.calcNF (applyList gx_nf ss_nf) = applyList (.sym f) (ws ++ ss_nf) := by
        rw [hgx_eq, ← applyList_append]
        rcases calcNF_applyList_normal_args_cases (Or.inr ⟨f, rfl⟩) hs_ty' hnorm_ws_s with
          heq | ⟨f', vs, _, hth, hnv, _, hfa, _, hnf_eq⟩
        · exact heq
        · have hth_nf : L.IsTheoryTerm (L.calcNF (applyList (.sym f) (ws ++ ss_nf))) := by
            rw [hnf_eq]
            exact L.isValue_imp_isTheory (L.evalTheory_spec hth hnv hfa).1
          exact absurd (L.calcNF_isTheoryTerm_iff.mp hth_nf) hnt_s'
      have hnf_val : ¬ L.isValue f := by
        intro hfv
        obtain ⟨har, _⟩ := hasType_applyList_arg hs_ty' (.sym f)
        have har0 := L.arity_eq_zero_of_isValue hfv
        have hnil : ws ++ ss_nf = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hnil] at hnt_s'
        exact hnt_s' (L.isValue_imp_isTheory hfv)
      rw [hnf_s]
      rw [hgx_eq, ← applyList_append]
      rcases calcNF_applyList_normal_args_cases (Or.inr ⟨f, rfl⟩) ht_ty' hnorm_ws_t with
        heq_t | ⟨f', vs, _, hth, hnv, _, hfa, hτt, hnf_t⟩
      · rw [heq_t]
        have hLen' : (ws ++ ss_nf).length = (ws ++ ts_nf).length := by simp [ss_nf, ts_nf, hLen]
        have hge_all : ∀ (j : ℕ) (hj : j < (ws ++ ss_nf).length),
            Ge S (ws ++ ss_nf)[j] ((ws ++ ts_nf)[j]'(hLen' ▸ hj)) := by
          intro j hj
          by_cases hlt : j < ws.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
            obtain ⟨_, harg⟩ := hasType_applyList_arg (hgx_eq ▸ hgx_ty) (.sym f)
            obtain ⟨_, hty_j⟩ := harg j hlt
            exact Ge.refl S hty_j.erase
          · have hge_w : ws.length ≤ j := Nat.le_of_not_lt hlt
            have hsub : j - ws.length < ss.length := by
              simp only [List.length_append, List.length_map, ss_nf] at hj; omega
            have h1 : (ws ++ ss_nf)[j] = L.calcNF (subst γ ss[j - ws.length]) := by
              rw [List.getElem_append_right hge_w]; simp [ss_nf]
            have h2 : (ws ++ ts_nf)[j]'(hLen' ▸ hj) =
                L.calcNF (subst γ (ts[j - ws.length]'(hLen ▸ hsub))) := by
              rw [List.getElem_append_right hge_w]; simp [ts_nf]
            rw [h1, h2]
            exact ih (j - ws.length) hsub
        classical
        by_cases hex_gt : ∃ (i : ℕ) (hi : i < (ws ++ ss_nf).length),
            i ∈ S.filter f ∧ Gt S (ws ++ ss_nf)[i] ((ws ++ ts_nf)[i]'(hLen' ▸ hi))
        · obtain ⟨i, hi, hmemi, hgti⟩ := hex_gt
          exact .ge_gt (.gt_args hs_ty'.erase (hτeq ▸ ht_ty'.erase) rfl (S.precEq_refl f) rfl
            hLen' (fun j hj _ ↦ hge_all j hj) i hi hmemi hgti)
        · refine .ge_eq (.args hs_ty'.erase (hτeq ▸ ht_ty'.erase) rfl (S.precEq_refl f) rfl
            hLen' fun j hj hmemj ↦ ?_)
          cases hge_all j hj with
          | ge_eq heq => exact heq
          | ge_gt hgt => exact absurd ⟨j, hj, hmemj, hgt⟩ hex_gt
      · rw [hnf_t]
        have heval := L.evalTheory_spec hth hnv hfa
        have hτs_base : eraseType τs = .base PUnit.unit := by
          rw [hτeq, hτt, eraseType_base]
        have hs_base : HasType S.symType S.varType (applyList (.sym f) (ws ++ ss_nf))
            (.base PUnit.unit) := hτs_base ▸ hs_ty'.erase
        have ht_base : HasType S.symType S.varType (.sym (L.evalTheory f' vs))
            (.base PUnit.unit) :=
          hasType_sym_base_erased (D := D) heval.2
        exact .ge_gt (gt_of_nonValue_base_value hnf_val heval.1 hs_base ht_base)
  | @ge_args f g ss ts τs τt hnt hs ht htyeq hτeq hpeq hfilt hLen _ ih =>
    obtain ⟨hnf, hnf_s⟩ := calcNF_subst_nonTheory_sym hnt hs hγ
    rw [hnf_s]
    have hs_ty' : HasType S.symType S.varType
        (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
      hnf_s ▸ (L.calcNF_hasType (hs.subst hγ)).erase
    rcases calcNF_subst_sym_cases ht hγ with hnf_t | ⟨v, hv, hvty, hnf_t⟩
    · rw [hnf_t]
      have ht_ty' : HasType S.symType S.varType
          (applyList (.sym g) (ts.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
        hτeq ▸ hnf_t ▸ (L.calcNF_hasType (ht.subst hγ)).erase
      have hLen' : (ss.map fun u ↦ L.calcNF (subst γ u)).length =
          (ts.map fun u ↦ L.calcNF (subst γ u)).length := by simp [hLen]
      classical
      by_cases hex_gt : ∃ (i : ℕ) (hi : i < ss.length), i ∈ D.filter f ∧
          Gt S (L.calcNF (subst γ ss[i])) (L.calcNF (subst γ (ts[i]'(hLen ▸ hi))))
      · obtain ⟨i, hi, hmemi, hgti⟩ := hex_gt
        refine .ge_gt (.gt_args hs_ty' ht_ty' htyeq (D.extPrecEq_of_nvPrecEq hpeq) hfilt hLen'
          (fun j hj hmemj ↦ ?_) i (by simp only [List.length_map]; exact hi) hmemi ?_)
        · have hj' : j < ss.length := by simpa using hj
          simpa only [List.getElem_map] using ih j hj' hmemj
        · simpa only [List.getElem_map] using hgti
      · refine .ge_eq (.args hs_ty' ht_ty' htyeq (D.extPrecEq_of_nvPrecEq hpeq) hfilt hLen'
          fun j hj hmemj ↦ ?_)
        have hj' : j < ss.length := by simpa using hj
        simp only [List.getElem_map]
        cases ih j hj' hmemj with
        | ge_eq heq => exact heq
        | ge_gt hgt => exact absurd ⟨j, hj', hmemj, hgt⟩ hex_gt
    · rw [hnf_t]
      obtain ⟨ι, hι⟩ := L.isValue_base hv
      have hτt_base : eraseType τt = .base PUnit.unit := by
        rw [← hvty, hι, eraseType_base]
      have hs_base : HasType S.symType S.varType
          (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (.base PUnit.unit) :=
        (hτeq.trans hτt_base) ▸ hs_ty'
      have ht_base : HasType S.symType S.varType (.sym v) (.base PUnit.unit) :=
        hasType_sym_base_erased (D := D) hι
      exact .ge_gt (gt_of_nonValue_base_value hnf hv hs_base ht_base)
  | ge_greater _ ih =>
    exact .ge_gt ih
  | @gt_theory s t ι hths htht hs ht hsub hent =>
    have hgr_s := L.isGroundTheoryTerm_subst hths (fun x hx ↦ hL x (hsub (Or.inl hx)))
    have hgr_t := L.isGroundTheoryTerm_subst htht (fun x hx ↦ hL x (hsub (Or.inr hx)))
    obtain ⟨v₁, hv₁, hty₁, hnf₁⟩ := calcNF_ground_theory_isValue hgr_s.1 hgr_s.2 (hs.subst hγ)
    obtain ⟨v₂, _, hty₂, hnf₂⟩ := calcNF_ground_theory_isValue hgr_t.1 hgr_t.2 (ht.subst hγ)
    have hgt_v : D.valGt ι v₁ v₂ :=
      hent γ hresp (fun x hx ↦ hL x (hsub hx)) v₁ v₂ hnf₁ hnf₂
    rw [hnf₁, hnf₂]
    have hty₁' : HasType S.symType S.varType (applyList (.sym v₁) []) (.base PUnit.unit) :=
      hasType_sym_base_erased (D := D) hty₁
    have hty₂' : HasType S.symType S.varType (applyList (.sym v₂) []) (.base PUnit.unit) :=
      hasType_sym_base_erased (D := D) hty₂
    have htail : ∀ j, ([] : List (RawTerm Sym Var)).length ≤ j →
        j < arity (S.symType v₁) → j ∈ S.filter v₁ := by
      intro j _ hj2
      simp [S, ConstrainedHORPOData.toHORPOSystem, arity_eraseType,
        L.arity_eq_zero_of_isValue hv₁] at hj2
    exact .gt_rpo hty₁' hty₂' (.rpo_copy hty₁' hty₂' htail (D.extPrecGt_of_valGt hgt_v)
      (fun i hi _ ↦ by simp at hi))
  | @gt_args f g ss ts τs τt hnt hs ht htyeq hτeq hpeq hfilt hLen _ i hi hmemi _ ih_ge ih_gt =>
    obtain ⟨hnf, hnf_s⟩ := calcNF_subst_nonTheory_sym hnt hs hγ
    rw [hnf_s]
    have hs_ty' : HasType S.symType S.varType
        (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
      hnf_s ▸ (L.calcNF_hasType (hs.subst hγ)).erase
    rcases calcNF_subst_sym_cases ht hγ with hnf_t | ⟨v, hv, hvty, hnf_t⟩
    · rw [hnf_t]
      have ht_ty' : HasType S.symType S.varType
          (applyList (.sym g) (ts.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
        hτeq ▸ hnf_t ▸ (L.calcNF_hasType (ht.subst hγ)).erase
      have hLen' : (ss.map fun u ↦ L.calcNF (subst γ u)).length =
          (ts.map fun u ↦ L.calcNF (subst γ u)).length := by simp [hLen]
      refine .gt_args hs_ty' ht_ty' htyeq (D.extPrecEq_of_nvPrecEq hpeq) hfilt hLen'
        (fun j hj hmemj ↦ ?_) i (by simp only [List.length_map]; exact hi) hmemi ?_
      · have hj' : j < ss.length := by simpa using hj
        simpa only [List.getElem_map] using ih_ge j hj' hmemj
      · simpa only [List.getElem_map] using ih_gt
    · rw [hnf_t]
      obtain ⟨ι, hι⟩ := L.isValue_base hv
      have hτt_base : eraseType τt = .base PUnit.unit := by
        rw [← hvty, hι, eraseType_base]
      have hs_base : HasType S.symType S.varType
          (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (.base PUnit.unit) :=
        (hτeq.trans hτt_base) ▸ hs_ty'
      have ht_base : HasType S.symType S.varType (.sym v) (.base PUnit.unit) :=
        hasType_sym_base_erased (D := D) hι
      exact gt_of_nonValue_base_value hnf hv hs_base ht_base
  | @gt_rpo s t τs τt hs ht hτeq _ ih =>
    exact .gt_rpo (L.calcNF_hasType (hs.subst hγ)).erase
      (hτeq ▸ (L.calcNF_hasType (ht.subst hγ)).erase) ih
  | @rpo_select f ss t τs τt hnt hs ht htail i hi hmemi _ ih =>
    obtain ⟨_, hnf_s⟩ := calcNF_subst_nonTheory_sym hnt hs hγ
    rw [hnf_s]
    have hs_ty' : HasType S.symType S.varType
        (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
      hnf_s ▸ (L.calcNF_hasType (hs.subst hγ)).erase
    have ht_ty' : HasType S.symType S.varType (L.calcNF (subst γ t)) (eraseType τt) :=
      (L.calcNF_hasType (ht.subst hγ)).erase
    have htail' : ∀ j, (ss.map fun u ↦ L.calcNF (subst γ u)).length ≤ j →
        j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      exact htail j (by simpa using hj1)
        (by simpa [S, ConstrainedHORPOData.toHORPOSystem] using hj2)
    refine .rpo_select hs_ty' ht_ty' htail' i (by simp only [List.length_map]; exact hi) hmemi ?_
    simpa only [List.getElem_map] using ih
  | @rpo_appl f ss t₀ ts τs τt hnt hs ht htail _ _ ih₀ ihs =>
    obtain ⟨hnf, hnf_s⟩ := calcNF_subst_nonTheory_sym hnt hs hγ
    rw [hnf_s]
    have hs_ty' : HasType S.symType S.varType
        (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
      hnf_s ▸ (L.calcNF_hasType (hs.subst hγ)).erase
    have htail' : ∀ j, (ss.map fun u ↦ L.calcNF (subst γ u)).length ≤ j →
        j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      exact htail j (by simpa using hj1)
        (by simpa [S, ConstrainedHORPOData.toHORPOSystem] using hj2)
    let t₀_nf := L.calcNF (subst γ t₀)
    have ht₀_norm : Relation.Normal (CalcStep L) t₀_nf := (L.calcNF_spec (subst γ t₀)).2
    let ts_nf := ts.map fun u ↦ L.calcNF (subst γ u)
    have hrtc_t : Relation.ReflTransGen (CalcStep L) (subst γ (applyList t₀ ts))
        (applyList t₀_nf ts_nf) := by
      rw [subst_applyList]
      exact calcStep_rtc_applyList (L.calcNF_spec (subst γ t₀)).1
        (calcStep_rtc_map_subst_calcNF L γ ts)
    have ht_nf_ty : HasType L.symType L.varType (applyList t₀_nf ts_nf) τt :=
      calcStep_rtc_hasType hrtc_t (ht.subst hγ)
    rw [L.calcNF_eq_of_rtc hrtc_t]
    rcases eq_applyList_var_or_sym t₀_nf with ⟨y, ws, ht₀_eq⟩ | ⟨g, ws, ht₀_eq⟩
    · have hws_norm : ∀ w ∈ ws, Relation.Normal (CalcStep L) w :=
        normal_args_of_normal_applyList (ht₀_eq ▸ ht₀_norm)
      have hnorm_all : ∀ w ∈ ws ++ ts_nf, Relation.Normal (CalcStep L) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hws_norm w hw
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact (L.calcNF_spec _).2
      have hty_flat : HasType L.symType L.varType (applyList (.var y) (ws ++ ts_nf)) τt := by
        rw [applyList_append, ← ht₀_eq]; exact ht_nf_ty
      have hnf_t : L.calcNF (applyList t₀_nf ts_nf) = applyList t₀_nf ts_nf := by
        rw [ht₀_eq, ← applyList_append]
        rcases calcNF_applyList_normal_args_cases (Or.inl ⟨y, rfl⟩) hty_flat hnorm_all with
          heq | ⟨_, _, hcon, _, _, _, _, _, _⟩
        · exact heq
        · cases hcon
      rw [hnf_t]
      refine .rpo_appl hs_ty' ht_nf_ty.erase htail' (hnf_s ▸ ih₀) fun i hi ↦ ?_
      have hi' : i < ts.length := by simpa [ts_nf] using hi
      simpa only [ts_nf, List.getElem_map] using (hnf_s ▸ ihs i hi')
    · have hws_norm : ∀ w ∈ ws, Relation.Normal (CalcStep L) w :=
        normal_args_of_normal_applyList (ht₀_eq ▸ ht₀_norm)
      have hnorm_all : ∀ w ∈ ws ++ ts_nf, Relation.Normal (CalcStep L) w := by
        intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · exact hws_norm w hw
        · obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw; exact (L.calcNF_spec _).2
      have hty_flat : HasType L.symType L.varType (applyList (.sym g) (ws ++ ts_nf)) τt := by
        rw [applyList_append, ← ht₀_eq]; exact ht_nf_ty
      rw [ht₀_eq, ← applyList_append]
      rcases calcNF_applyList_normal_args_cases (Or.inr ⟨g, rfl⟩) hty_flat hnorm_all with
        heq | ⟨f', vs, _, hth, hnv, _, hfa, _, hnf_eq⟩
      · rw [heq, applyList_append, ← ht₀_eq]
        refine .rpo_appl hs_ty' ht_nf_ty.erase htail' (hnf_s ▸ ih₀) fun i hi ↦ ?_
        have hi' : i < ts.length := by simpa [ts_nf] using hi
        simpa only [ts_nf, List.getElem_map] using (hnf_s ▸ ihs i hi')
      · rw [hnf_eq]
        have heval := L.evalTheory_spec hth hnv hfa
        have ht_val : HasType S.symType S.varType (applyList (.sym (L.evalTheory f' vs)) [])
            (eraseType (L.symType (L.evalTheory f' vs))) := (HasType.sym _).erase
        exact .rpo_copy hs_ty' ht_val htail' (D.extPrecGt_nonValue_value hnf heval.1)
          (fun i hi _ ↦ by simp at hi)
  | @rpo_copy f g ss ts τs τt hnt hs ht htail hpgt _ ih =>
    obtain ⟨hnf, hnf_s⟩ := calcNF_subst_nonTheory_sym hnt hs hγ
    rw [hnf_s]
    have hs_ty' : HasType S.symType S.varType
        (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
      hnf_s ▸ (L.calcNF_hasType (hs.subst hγ)).erase
    have htail' : ∀ j, (ss.map fun u ↦ L.calcNF (subst γ u)).length ≤ j →
        j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      exact htail j (by simpa using hj1)
        (by simpa [S, ConstrainedHORPOData.toHORPOSystem] using hj2)
    rcases calcNF_subst_sym_cases ht hγ with hnf_t | ⟨v, hv, _, hnf_t⟩
    · rw [hnf_t]
      have ht_ty' : HasType S.symType S.varType
          (applyList (.sym g) (ts.map fun u ↦ L.calcNF (subst γ u))) (eraseType τt) :=
        hnf_t ▸ (L.calcNF_hasType (ht.subst hγ)).erase
      refine .rpo_copy hs_ty' ht_ty' htail' (D.extPrecGt_of_nvPrecGt hpgt) fun i hi hmemi ↦ ?_
      have hi' : i < ts.length := by simpa using hi
      simpa only [List.getElem_map] using (hnf_s ▸ ih i hi' hmemi)
    · rw [hnf_t]
      have ht_val : HasType S.symType S.varType (applyList (.sym v) [])
          (eraseType (L.symType v)) := (HasType.sym v).erase
      exact .rpo_copy hs_ty' ht_val htail' (D.extPrecGt_nonValue_value hnf hv)
        (fun i hi _ ↦ by simp at hi)
  | @rpo_lex f g ss ts τs τt hnt hs ht htail hpeq i his hit hmemf hmemg hpref _ _ _
      ih_ge ih_gt ih_rpo =>
    obtain ⟨hnf, hnf_s⟩ := calcNF_subst_nonTheory_sym hnt hs hγ
    rw [hnf_s]
    have hs_ty' : HasType S.symType S.varType
        (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
      hnf_s ▸ (L.calcNF_hasType (hs.subst hγ)).erase
    have htail' : ∀ j, (ss.map fun u ↦ L.calcNF (subst γ u)).length ≤ j →
        j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      exact htail j (by simpa using hj1)
        (by simpa [S, ConstrainedHORPOData.toHORPOSystem] using hj2)
    rcases calcNF_subst_sym_cases ht hγ with hnf_t | ⟨v, hv, _, hnf_t⟩
    · rw [hnf_t]
      let ss_nf := ss.map fun u ↦ L.calcNF (subst γ u)
      let ts_nf := ts.map fun u ↦ L.calcNF (subst γ u)
      have ht_ty' : HasType S.symType S.varType (applyList (.sym g) ts_nf) (eraseType τt) :=
        hnf_t ▸ (L.calcNF_hasType (ht.subst hγ)).erase
      have his_nf : i < ss_nf.length := by simp [ss_nf, his]
      have hit_nf : i < ts_nf.length := by simp [ts_nf, hit]
      obtain ⟨i', hii, his', hit', hmemf', heq_prev, hgt_i'⟩ :=
        exists_min_strict_index (S := S) (π := D.filter f) (ss := ss_nf) (ts := ts_nf)
          his_nf hit_nf hmemf
          (fun j hjs hjt hji hmemj ↦ by
            have hjs0 : j < ss.length := by simpa [ss_nf] using hjs
            have hjt0 : j < ts.length := by simpa [ts_nf] using hjt
            simpa only [ss_nf, ts_nf, List.getElem_map] using ih_ge j hjs0 hjt0 hji hmemj)
          (by simpa only [ss_nf, ts_nf, List.getElem_map] using ih_gt)
      have hmemg' : i' ∈ D.filter g := (hpref i' hii).mp hmemf'
      refine .rpo_lex hs_ty' ht_ty' htail' (D.extPrecEq_of_nvPrecEq hpeq)
        i' his' hit' hmemf' hmemg' (fun j hj ↦ hpref j (le_trans hj hii)) heq_prev hgt_i'
        fun j hjt hij hmemj ↦ ?_
      have hjt0 : j < ts.length := by simpa [ts_nf] using hjt
      rcases lt_trichotomy j i with hji | rfl | hij_i
      · -- `i' < j < i`: select `ss_nf[j] ⊒ ts_nf[j]` via `rpo_select`.
        have hmemf_j : j ∈ D.filter f := (hpref j (le_of_lt hji)).mpr hmemj
        have hjs0 : j < ss.length := lt_trans hji his
        have hjs_nf : j < ss_nf.length := by simp [ss_nf, hjs0]
        have hge_j : Ge S ss_nf[j] ts_nf[j] := by
          simpa only [ss_nf, ts_nf, List.getElem_map] using ih_ge j hjs0 hjt0 hji hmemf_j
        obtain ⟨_, _, ht_j⟩ := Ge.same_type hge_j
        exact .rpo_select hs_ty' ht_j htail' j hjs_nf hmemf_j hge_j
      · -- `j = i`: select `ss_nf[j] ⊐ ts_nf[j]` via `rpo_select`.
        have hge_j : Ge S ss_nf[j] ts_nf[j] :=
          .ge_gt (by simpa only [ss_nf, ts_nf, List.getElem_map] using ih_gt)
        obtain ⟨_, _, ht_j⟩ := Ge.same_type hge_j
        exact .rpo_select hs_ty' ht_j htail' j his_nf hmemf hge_j
      · -- `j > i`: directly by IH on `rpo`.
        simpa only [ts_nf, List.getElem_map] using (hnf_s ▸ ih_rpo j hjt0 hij_i hmemj)
    · rw [hnf_t]
      have ht_val : HasType S.symType S.varType (applyList (.sym v) [])
          (eraseType (L.symType v)) := (HasType.sym v).erase
      exact .rpo_copy hs_ty' ht_val htail' (D.extPrecGt_nonValue_value hnf hv)
        (fun i hi _ ↦ by simp at hi)
  | @rpo_th f ss t τs ι hnt hs htail htht ht hsub =>
    obtain ⟨hnf, hnf_s⟩ := calcNF_subst_nonTheory_sym hnt hs hγ
    rw [hnf_s]
    have hs_ty' : HasType S.symType S.varType
        (applyList (.sym f) (ss.map fun u ↦ L.calcNF (subst γ u))) (eraseType τs) :=
      hnf_s ▸ (L.calcNF_hasType (hs.subst hγ)).erase
    have htail' : ∀ j, (ss.map fun u ↦ L.calcNF (subst γ u)).length ≤ j →
        j < arity (S.symType f) → j ∈ S.filter f := by
      intro j hj1 hj2
      exact htail j (by simpa using hj1)
        (by simpa [S, ConstrainedHORPOData.toHORPOSystem] using hj2)
    have hgr_t := L.isGroundTheoryTerm_subst htht (fun x hx ↦ hL x (hsub hx))
    obtain ⟨v, hv, _, hnf_t⟩ := calcNF_ground_theory_isValue hgr_t.1 hgr_t.2 (ht.subst hγ)
    rw [hnf_t]
    have ht_val : HasType S.symType S.varType (applyList (.sym v) [])
        (eraseType (L.symType v)) := (HasType.sym v).erase
    exact .rpo_copy hs_ty' ht_val htail' (D.extPrecGt_nonValue_value hnf hv)
      (fun i hi _ ↦ by simp at hi)

/-- Lemma 9, part 1 (`main.tex:596`): `⊒` covers `succeq_φ^L`. -/
public theorem constrainedGe_covered {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    Covers L (Ge D.toHORPOSystem) (ConstrainedGe D) :=
  fun _ _ _ _ h _ hresp hL ↦ constrained_coverage h hresp hL

/-- Lemma 9, part 2 (`main.tex:597`): `⊐` covers `succ_φ^L`. -/
public theorem constrainedGt_covered {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    Covers L (Gt D.toHORPOSystem) (ConstrainedGt D) :=
  fun _ _ _ _ h _ hresp hL ↦ constrained_coverage h hresp hL

/-- Lemma 9, part 3 (`main.tex:598`): `⊐⊐` covers `succsucc_φ^L`. -/
public theorem constrainedRpo_covered {Base : Type u} {Sym : Type v} {Var : Type w}
    {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    Covers L (Rpo D.toHORPOSystem) (ConstrainedRpo D) :=
  fun _ _ _ _ h _ hresp hL ↦ constrained_coverage h hresp hL

/-! ### Main Theorem (`main.tex:667`): `(succeq, succ)` is a constrained reduction pair -/

/-- Main Theorem (`main.tex:667`): the constrained HORPO pair `(ConstrainedGe D, ConstrainedGt D)`
forms a constrained reduction pair in the sense of Definition 1 (`def:redpair`). -/
public theorem constrainedHORPO_isConstrainedReductionPair {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    IsConstrainedReductionPair L (ConstrainedGe D) (ConstrainedGt D) := by
  refine ⟨Ge D.toHORPOSystem, Gt D.toHORPOSystem, ?_, constrainedGe_covered D, ?_,
    constrainedGt_covered D, ?_, Or.inl (fun _ _ _ h₁ h₂ ↦ ge_gt_transGen h₁ h₂), ?_⟩
  · intro s τ hs
    exact Ge.refl D.toHORPOSystem hs.erase
  · rw [Relation.Terminating.iff_forall_sn]
    intro ⟨s, _⟩
    exact Relation.SN.onFun_of_image (f := Subtype.val)
      ((gt_terminating D.toHORPOSystem).apply s)
  · intro s t τ hs hstep
    exact calcStep_sub_ge D hs hstep
  · intro C s t σ τ hC hs _ hge
    exact Ge.context_mono hC.erase hs.erase hge

/-- Main Theorem restricted to same-type pairs matching Definition 1 (`main.tex:97,667`). -/
public theorem constrainedHORPO_sameType_isConstrainedReductionPair {Base : Type u} {Sym : Type v}
    {Var : Type w} {L : LCSTRS Base Sym Var} (D : ConstrainedHORPOData L) :
    IsConstrainedReductionPair L (ConstrainedGeSameType D) (ConstrainedGtSameType D) := by
  obtain ⟨sqge, sqgt, hrefl, hcov_ge, hwf, hcov_gt, hcalc, hcomp, hmono⟩ :=
    constrainedHORPO_isConstrainedReductionPair D
  exact ⟨sqge, sqgt, hrefl,
    fun s t φ Lset h γ hresp hL ↦ hcov_ge s t φ Lset h.2 γ hresp hL,
    hwf,
    fun s t φ Lset h γ hresp hL ↦ hcov_gt s t φ Lset h.2 γ hresp hL,
    hcalc, hcomp, hmono⟩

end Papers.arxiv_2406_18493
