module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ineke van der Berg, Andrea De Domenico, Giuseppe Greco, Krishna B. Manoorkar, Alessandra
Palmigiano, and Mattia Panettiere, "Labelled calculi for the logics of rough concepts",
arXiv:2401.10143 (v1), https://arxiv.org/abs/2401.10143v1. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2401_10143.RelationalSoundness

/-!
# Syntactic Completeness of $\mathbf{R.L}\Sigma$ and $\mathbf{R.L}$

General formula-identity admissibility, uniform propositional substitution admissibility,
object-label renaming, and full syntactic completeness of the relational labelled sequent calculi
$\mathbf{R.L}\Sigma$ and $\mathbf{R.L}$ with respect to the Hilbert calculi $\mathbf{L}.\Sigma$
and $\mathbf{L}$.

## Main declarations

- `Papers.arxiv_2401_10143.RLDerives.id_objForm`,
  `Papers.arxiv_2401_10143.RLDerives.id_featForm`: general formula identity admissibility in
  $\mathbf{R.L}\Sigma$ over infinite label sets.
- `Papers.arxiv_2401_10143.RLDerives.substAll`, `Papers.arxiv_2401_10143.RLDerives.subst`,
  `Papers.arxiv_2401_10143.RLDerives.rename_singleton_objForm`: simultaneous and single-variable
  substitution admissibility and object-label renaming.
- `Papers.arxiv_2401_10143.RLDerives.derive_extAxiom`,
  `Papers.arxiv_2401_10143.RLDerives.complete_ext`,
  `Papers.arxiv_2401_10143.RLDerives.complete_basic`,
  `Papers.arxiv_2401_10143.RLDerives.complete_ext_nat`: syntactic completeness of
  $\mathbf{R.L}\Sigma$ and $\mathbf{R.L}$ for `DerivesExt S` and `Derives ∅`.
- `Papers.arxiv_2401_10143.RLDerives.derivesExt_imp_and_validOnFrame`: combined syntactic
  completeness and semantic soundness bridge between $\mathbf{L}.\Sigma$, $\mathbf{R.L}\Sigma$,
  and enriched formal contexts.

## Source correspondence

- `main.tex`,
  `arXiv:2401.10143v1`: `RLDerives.id_objForm`, `RLDerives.id_featForm`, `RLDerives.substAll`,
  `RLDerives.subst`, `RLDerives.derive_extAxiom`, `RLDerives.complete_ext`,
  `RLDerives.complete_basic`, `RLDerives.derivesExt_imp_and_validOnFrame`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_10143

universe u v w

namespace RLDerives

section IdentityAndSubstitution

variable {ObjLbl FeatLbl : Type u} [Infinite ObjLbl] [Infinite FeatLbl] {PropVar : Type w}

private theorem id_both (S : Set ExtensionAxiom) (φ : Formula PropVar) :
    (∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
      RLDerives S (.objForm a φ ::ₘ Γ) (.objForm a φ ::ₘ Δ)) ∧
    (∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl),
      RLDerives S (.featForm x φ ::ₘ Γ) (.featForm x φ ::ₘ Δ)) := by
  induction φ with
  | bot =>
    refine ⟨fun Γ Δ a ↦ ?_, fun Γ Δ x ↦ .botR (_ ::ₘ Γ) Δ x⟩
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh Γ Δ
    exact .switchXA x a .bot .bot hx (.botR _ _ x)
  | top =>
    refine ⟨fun Γ Δ a ↦ .topR (_ ::ₘ Γ) Δ a, fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .switchAX a x .top .top ha (.topR _ _ a)
  | var p =>
    exact ⟨fun Γ Δ a ↦ .idObj Γ Δ a p, fun Γ Δ x ↦ .idFeat Γ Δ x p⟩
  | and ψ χ ihψ ihχ =>
    have hobj : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
        RLDerives S (.objForm a (.and ψ χ) ::ₘ Γ) (.objForm a (.and ψ χ) ::ₘ Δ) := by
      intro Γ Δ a
      have h₂ : RLDerives S (.objForm a ψ ::ₘ .objForm a χ ::ₘ Γ) (.objForm a χ ::ₘ Δ) := by
        rw [Multiset.cons_swap]
        exact ihχ.1 _ _ a
      exact .andR a ψ χ (.andL a ψ χ (ihψ.1 _ _ a)) (.andL a ψ χ h₂)
    refine ⟨hobj, fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .switchAX a x (.and ψ χ) (.and ψ χ) ha (hobj Γ Δ a)
  | or ψ χ ihψ ihχ =>
    have hfeat : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl),
        RLDerives S (.featForm x (.or ψ χ) ::ₘ Γ) (.featForm x (.or ψ χ) ::ₘ Δ) := by
      intro Γ Δ x
      have h₂ : RLDerives S (.featForm x ψ ::ₘ .featForm x χ ::ₘ Γ) (.featForm x χ ::ₘ Δ) := by
        rw [Multiset.cons_swap]
        exact ihχ.2 _ _ x
      exact .orL x ψ χ (.orR x ψ χ (ihψ.2 _ _ x)) (.orR x ψ χ h₂)
    refine ⟨fun Γ Δ a ↦ ?_, hfeat⟩
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh Γ Δ
    exact .switchXA x a (.or ψ χ) (.or ψ χ) hx (hfeat Γ Δ x)
  | box ψ ih =>
    have hobj : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
        RLDerives S (.objForm a (.box ψ) ::ₘ Γ) (.objForm a (.box ψ) ::ₘ Δ) := by
      intro Γ Δ a
      obtain ⟨x, hx⟩ := Sequent.exists_featFresh (.objForm a (.box ψ) ::ₘ Γ) Δ
      refine .boxR x a ψ hx ?_
      rw [Multiset.cons_swap]
      refine .boxL a x ψ ?_
      rw [Multiset.cons_swap]
      exact ih.2 _ _ x
    refine ⟨hobj, fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .switchAX a x (.box ψ) (.box ψ) ha (hobj Γ Δ a)
  | dia ψ ih =>
    have hfeat : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl),
        RLDerives S (.featForm x (.dia ψ) ::ₘ Γ) (.featForm x (.dia ψ) ::ₘ Δ) := by
      intro Γ Δ x
      obtain ⟨a, ha⟩ := Sequent.exists_objFresh (.featForm x (.dia ψ) ::ₘ Γ) Δ
      refine .diaL a x ψ ha ?_
      rw [Multiset.cons_swap]
      refine .diaR x a ψ ?_
      rw [Multiset.cons_swap]
      exact ih.1 _ _ a
    refine ⟨fun Γ Δ a ↦ ?_, hfeat⟩
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh Γ Δ
    exact .switchXA x a (.dia ψ) (.dia ψ) hx (hfeat Γ Δ x)
  | rhd ψ ih =>
    have hobj : ∀ (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl),
        RLDerives S (.objForm a (.rhd ψ) ::ₘ Γ) (.objForm a (.rhd ψ) ::ₘ Δ) := by
      intro Γ Δ a
      obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding (.objForm a (.rhd ψ) ::ₘ Γ) Δ [a]
      refine .rhdR b a ψ hb (by simpa using hbne) ?_
      rw [Multiset.cons_swap]
      refine .rhdL a b ψ ?_
      rw [Multiset.cons_swap]
      exact ih.1 _ _ b
    refine ⟨hobj, fun Γ Δ x ↦ ?_⟩
    obtain ⟨a, ha⟩ := Sequent.exists_objFresh Γ Δ
    exact .switchAX a x (.rhd ψ) (.rhd ψ) ha (hobj Γ Δ a)

/-- General object-formula identity in $\mathbf{R.L}\Sigma$ for arbitrary $\mathcal{L}$-formulas
`φ` over infinite label sets. -/
theorem id_objForm {S : Set ExtensionAxiom} (φ : Formula PropVar)
    (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (a : ObjLbl) :
    RLDerives S (.objForm a φ ::ₘ Γ) (.objForm a φ ::ₘ Δ) :=
  (id_both S φ).1 Γ Δ a

/-- General feature-formula identity in $\mathbf{R.L}\Sigma$ for arbitrary $\mathcal{L}$-formulas
`φ` over infinite label sets. -/
theorem id_featForm {S : Set ExtensionAxiom} (φ : Formula PropVar)
    (Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)) (x : FeatLbl) :
    RLDerives S (.featForm x φ ::ₘ Γ) (.featForm x φ ::ₘ Δ) :=
  (id_both S φ).2 Γ Δ x

/-- Admissibility of simultaneous propositional substitution `SeqItem.substAll` in
$\mathbf{R.L}\Sigma$ over infinite label sets. -/
theorem substAll {S : Set ExtensionAxiom} {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    (σ : PropVar → Formula PropVar) (h : RLDerives S Γ Δ) :
    RLDerives S (Γ.map (SeqItem.substAll σ)) (Δ.map (SeqItem.substAll σ)) := by
  have hof {a : ObjLbl} {Γ' Δ' : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
      (hf : Sequent.ObjFresh a Γ' Δ') :
      Sequent.ObjFresh a (Γ'.map (SeqItem.substAll σ)) (Δ'.map (SeqItem.substAll σ)) :=
    (Sequent.objFresh_map_substAll a σ Γ' Δ').mpr hf
  have hff {x : FeatLbl} {Γ' Δ' : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
      (hf : Sequent.FeatFresh x Γ' Δ') :
      Sequent.FeatFresh x (Γ'.map (SeqItem.substAll σ)) (Δ'.map (SeqItem.substAll σ)) :=
    (Sequent.featFresh_map_substAll x σ Γ' Δ').mpr hf
  induction h with
  | idObj Γ Δ a p => simpa using id_objForm (σ p) _ _ a
  | idFeat Γ Δ x p => simpa using id_featForm (σ p) _ _ x
  | botR _ _ x => simpa using .botR _ _ x
  | topR _ _ a => simpa using .topR _ _ a
  | wkL γ _ ih => simpa using .wkL (γ.substAll σ) ih
  | wkR δ _ ih => simpa using .wkR (δ.substAll σ) ih
  | cutObj a φ _ _ ih₁ ih₂ =>
    simpa [Multiset.map_add] using
      .cutObj a (φ.substAll σ) (by simpa using ih₁) (by simpa using ih₂)
  | cutFeat x φ _ _ ih₁ ih₂ =>
    simpa [Multiset.map_add] using
      .cutFeat x (φ.substAll σ) (by simpa using ih₁) (by simpa using ih₂)
  | switchXA x a φ ψ hf _ ih =>
    simpa using .switchXA x a (φ.substAll σ) (ψ.substAll σ) (hff hf) (by simpa using ih)
  | switchAX a x φ ψ hf _ ih =>
    simpa using .switchAX a x (φ.substAll σ) (ψ.substAll σ) (hof hf) (by simpa using ih)
  | switchDia1 hR b a x φ hf hne _ ih =>
    simpa using .switchDia1 hR b a x (φ.substAll σ) (hof hf) hne (by simpa using ih)
  | switchDia1Inv hR x b a φ hf _ ih =>
    simpa using .switchDia1Inv hR x b a (φ.substAll σ) (hff hf) (by simpa using ih)
  | switchDia2 hR b a x φ hf hne _ ih =>
    simpa using .switchDia2 hR b a x (φ.substAll σ) (hof hf) hne (by simpa using ih)
  | switchDia2Inv hR x b a φ hf _ ih =>
    simpa using .switchDia2Inv hR x b a (φ.substAll σ) (hff hf) (by simpa using ih)
  | switchBox1 hR a y x φ hf _ ih =>
    simpa using .switchBox1 hR a y x (φ.substAll σ) (hof hf) (by simpa using ih)
  | switchBox1Inv hR y x a φ hf hne _ ih =>
    simpa using .switchBox1Inv hR y x a (φ.substAll σ) (hff hf) hne (by simpa using ih)
  | switchBox2 hR a y x φ hf _ ih =>
    simpa using .switchBox2 hR a y x (φ.substAll σ) (hof hf) (by simpa using ih)
  | switchBox2Inv hR y x a φ hf hne _ ih =>
    simpa using .switchBox2Inv hR y x a (φ.substAll σ) (hff hf) hne (by simpa using ih)
  | switchRhd1 hR y c a φ hf _ ih =>
    simpa using .switchRhd1 hR y c a (φ.substAll σ) (hff hf) (by simpa using ih)
  | switchRhd1Inv hR c a y φ hf hne _ ih =>
    simpa using .switchRhd1Inv hR c a y (φ.substAll σ) (hof hf) hne (by simpa using ih)
  | switchRhd2 hR y c a φ hf _ ih =>
    simpa using .switchRhd2 hR y c a (φ.substAll σ) (hff hf) (by simpa using ih)
  | switchRhd2Inv hR c a y φ hf hne _ ih =>
    simpa using .switchRhd2Inv hR c a y (φ.substAll σ) (hof hf) hne (by simpa using ih)
  | approxX x a φ hf _ ih => simpa using .approxX x a (φ.substAll σ) (hff hf) (by simpa using ih)
  | approxA a x φ hf _ ih => simpa using .approxA a x (φ.substAll σ) (hof hf) (by simpa using ih)
  | pureSwitchIS hT hT' x a u v hf hu hv _ ih =>
    simpa using .pureSwitchIS hT hT' x a u v (hff hf) hu hv (by simpa using ih)
  | pureSwitchISInv hT hT' a x u v hf hu hv _ ih =>
    simpa using .pureSwitchISInv hT hT' a x u v (hof hf) hu hv (by simpa using ih)
  | pureSwitchJT hS₁ hS₂ a x u v hf hu hv _ ih =>
    simpa using .pureSwitchJT hS₁ hS₂ a x u v (hof hf) hu hv (by simpa using ih)
  | pureSwitchJTInv hS₁ hS₂ x a u v hf hu hv _ ih =>
    simpa using .pureSwitchJTInv hS₁ hS₂ x a u v (hff hf) hu hv (by simpa using ih)
  | idIJR hS₁ a u _ ih => simpa using .idIJR hS₁ a u (by simpa using ih)
  | idJIR hT x u _ ih => simpa using .idJIR hT x u (by simpa using ih)
  | idIJL hS₁ a u _ ih => simpa using .idIJL hS₁ a u (by simpa using ih)
  | idJIL hT x u _ ih => simpa using .idJIL hT x u (by simpa using ih)
  | adjDiaBlackBox x a _ ih => simpa using .adjDiaBlackBox x a (by simpa using ih)
  | adjDiaBlackBoxInv a x _ ih => simpa using .adjDiaBlackBoxInv a x (by simpa using ih)
  | adjBlackDiaBox a x _ ih => simpa using .adjBlackDiaBox a x (by simpa using ih)
  | adjBlackDiaBoxInv x a _ ih => simpa using .adjBlackDiaBoxInv x a (by simpa using ih)
  | adjRhdBlackRhd a b _ ih => simpa using .adjRhdBlackRhd a b (by simpa using ih)
  | adjRhdBlackRhdInv a b _ ih => simpa using .adjRhdBlackRhdInv a b (by simpa using ih)
  | andL a φ ψ _ ih => simpa using .andL a (φ.substAll σ) (ψ.substAll σ) (by simpa using ih)
  | andR a φ ψ _ _ ih₁ ih₂ =>
    simpa using .andR a (φ.substAll σ) (ψ.substAll σ) (by simpa using ih₁) (by simpa using ih₂)
  | orL x φ ψ _ _ ih₁ ih₂ =>
    simpa using .orL x (φ.substAll σ) (ψ.substAll σ) (by simpa using ih₁) (by simpa using ih₂)
  | orR x φ ψ _ ih => simpa using .orR x (φ.substAll σ) (ψ.substAll σ) (by simpa using ih)
  | boxL a x φ _ ih => simpa using .boxL a x (φ.substAll σ) (by simpa using ih)
  | boxR x a φ hf _ ih => simpa using .boxR x a (φ.substAll σ) (hff hf) (by simpa using ih)
  | diaL a x φ hf _ ih => simpa using .diaL a x (φ.substAll σ) (hof hf) (by simpa using ih)
  | diaR x a φ _ ih => simpa using .diaR x a (φ.substAll σ) (by simpa using ih)
  | rhdL a b φ _ ih => simpa using .rhdL a b (φ.substAll σ) (by simpa using ih)
  | rhdR b a φ hf hne _ ih => simpa using .rhdR b a (φ.substAll σ) (hof hf) hne (by simpa using ih)
  | extBoxRefl h a x _ ih => simpa using .extBoxRefl h a x (by simpa using ih)
  | extDiaRefl h x a _ ih => simpa using .extDiaRefl h x a (by simpa using ih)
  | extBoxDiaSymm h x a _ ih => simpa using .extBoxDiaSymm h x a (by simpa using ih)
  | extDiaBoxSymm h x a _ ih => simpa using .extDiaBoxSymm h x a (by simpa using ih)
  | extBoxTrans h a z x _ ih => simpa using .extBoxTrans h a z x (by simpa using ih)
  | extDiaTrans h x b a _ ih => simpa using .extDiaTrans h x b a (by simpa using ih)
  | extRhdSymm h a b _ ih => simpa using .extRhdSymm h a b (by simpa using ih)

/-- Admissibility of single-variable formula substitution `SeqItem.subst` in $\mathbf{R.L}\Sigma$
over infinite label sets. -/
theorem subst {S : Set ExtensionAxiom} {Γ Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    (p : PropVar) (χ : Formula PropVar) (h : RLDerives S Γ Δ) :
    RLDerives S (Γ.map fun γ ↦ γ.subst p χ) (Δ.map fun δ ↦ δ.subst p χ) :=
  h.substAll _

end IdentityAndSubstitution

/-- Object-label renaming on singleton formula sequents via $S_{ax}$ followed by $S_{xa}$. -/
theorem rename_singleton_objForm {ObjLbl FeatLbl : Type u} [Infinite FeatLbl] {PropVar : Type w}
    {S : Set ExtensionAxiom} {a : ObjLbl} {φ ψ : Formula PropVar} (b : ObjLbl)
    (h : RLDerives (FeatLbl := FeatLbl) S {.objForm a φ} {.objForm a ψ}) :
    RLDerives (FeatLbl := FeatLbl) S {.objForm b φ} {.objForm b ψ} := by
  obtain ⟨x, hx⟩ := Sequent.exists_featFresh (0 : Multiset (SeqItem ObjLbl FeatLbl PropVar)) 0
  exact .switchXA x b φ ψ hx (.switchAX a x φ ψ (Sequent.objFresh_zero_zero a) h)

private lemma swap_ant {ObjLbl FeatLbl : Type u} {PropVar : Type w} {S : Set ExtensionAxiom}
    {γ₁ γ₂ : SeqItem ObjLbl FeatLbl PropVar} {Δ : Multiset (SeqItem ObjLbl FeatLbl PropVar)}
    (h : RLDerives S (γ₂ ::ₘ γ₁ ::ₘ 0) Δ) : RLDerives S (γ₁ ::ₘ {γ₂}) Δ := by
  rw [← Multiset.cons_zero, Multiset.cons_swap]
  exact h

private lemma wk_singleton {ObjLbl FeatLbl : Type u} {PropVar : Type w} {S : Set ExtensionAxiom}
    {γ δ η₁ η₂ : SeqItem ObjLbl FeatLbl PropVar} (h : RLDerives S {η₁} {η₂}) :
    RLDerives S (γ ::ₘ η₁ ::ₘ 0) (η₂ ::ₘ δ ::ₘ 0) := by
  rw [Multiset.cons_swap (a := η₂)]
  exact .wkL γ (.wkR δ h)

section SyntacticCompleteness

variable {ObjLbl FeatLbl : Type u} [Infinite ObjLbl] [Infinite FeatLbl] {PropVar : Type w}

private theorem derive_box_and {S : Set ExtensionAxiom} (a : ObjLbl) (φ ψ : Formula PropVar) :
    RLDerives (FeatLbl := FeatLbl) S
      {.objForm a (.and (.box φ) (.box ψ))} {.objForm a (.box (.and φ ψ))} := by
  let Γ₀ : Multiset (SeqItem ObjLbl FeatLbl PropVar) := {.objForm a (.and (.box φ) (.box ψ))}
  obtain ⟨x, hx⟩ := Sequent.exists_featFresh Γ₀ 0
  obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding Γ₀ 0 [a]
  refine .boxR x a (.and φ ψ) hx (.adjBlackDiaBoxInv x a ?_)
  refine .switchDia1 (R := .rBlackDia) (by simp) b a x (.and φ ψ) hb (by simpa using hbne)
    (.andR b φ ψ ?_ ?_)
  · refine .switchDia1Inv (R := .rBlackDia) (by simp) x b a φ hx (.adjBlackDiaBox a x ?_)
    refine swap_ant (.andL a (.box φ) (.box ψ) ?_)
    rw [Multiset.cons_swap]
    refine .wkL _ (.boxL a x φ ?_)
    rw [Multiset.cons_swap]
    exact id_featForm φ _ _ x
  · refine .switchDia1Inv (R := .rBlackDia) (by simp) x b a ψ hx (.adjBlackDiaBox a x ?_)
    refine swap_ant (.andL a (.box φ) (.box ψ) (.wkL _ (.boxL a x ψ ?_)))
    rw [Multiset.cons_swap]
    exact id_featForm ψ _ _ x

private theorem derive_dia_or {S : Set ExtensionAxiom} (a : ObjLbl) (φ ψ : Formula PropVar) :
    RLDerives (FeatLbl := FeatLbl) S
      {.objForm a (.dia (.or φ ψ))} {.objForm a (.or (.dia φ) (.dia ψ))} := by
  obtain ⟨x, hx⟩ := Sequent.exists_featFresh (0 : Multiset (SeqItem ObjLbl FeatLbl PropVar)) 0
  refine .switchXA x a (.dia (.or φ ψ)) (.or (.dia φ) (.dia ψ)) hx ?_
  let Γ₀ : Multiset (SeqItem ObjLbl FeatLbl PropVar) := {.featForm x (.or (.dia φ) (.dia ψ))}
  obtain ⟨b, hb⟩ := Sequent.exists_objFresh Γ₀ 0
  obtain ⟨y, hy, hyx⟩ := Sequent.exists_featFresh_avoiding Γ₀ 0 [x]
  refine .diaL b x (.or φ ψ) hb (.adjDiaBlackBoxInv b x ?_)
  refine .switchBox1Inv (R := .rBlackBox) (by simp) y x b (.or φ ψ) hy (by simpa using hyx)
    (.orL y φ ψ ?_ ?_)
  · refine .switchBox1 (R := .rBlackBox) (by simp) b y x φ hb (.adjDiaBlackBox x b ?_)
    refine swap_ant (.orR x (.dia φ) (.dia ψ) ?_)
    rw [Multiset.cons_swap]
    refine .wkL _ (.diaR x b φ ?_)
    rw [Multiset.cons_swap]
    exact id_objForm φ _ _ b
  · refine .switchBox1 (R := .rBlackBox) (by simp) b y x ψ hb (.adjDiaBlackBox x b ?_)
    refine swap_ant (.orR x (.dia φ) (.dia ψ) (.wkL _ (.diaR x b ψ ?_)))
    rw [Multiset.cons_swap]
    exact id_objForm ψ _ _ b

private theorem derive_rhd_or {S : Set ExtensionAxiom} (a : ObjLbl) (φ ψ : Formula PropVar) :
    RLDerives (FeatLbl := FeatLbl) S
      {.objForm a (.and (.rhd φ) (.rhd ψ))} {.objForm a (.rhd (.or φ ψ))} := by
  let Γ₀ : Multiset (SeqItem ObjLbl FeatLbl PropVar) := {.objForm a (.and (.rhd φ) (.rhd ψ))}
  obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding Γ₀ 0 [a]
  obtain ⟨y, hy⟩ := Sequent.exists_featFresh Γ₀ 0
  have hbne' : b ≠ a := by simpa using hbne
  refine .rhdR b a (.or φ ψ) hb hbne' (.adjRhdBlackRhdInv b a ?_)
  refine .switchRhd1 (R := .rBlackRhd) (by simp) y b a (.or φ ψ) hy (.orL y φ ψ ?_ ?_)
  · refine .switchRhd1Inv (R := .rBlackRhd) (by simp) b a y φ hb hbne' (.adjRhdBlackRhd a b ?_)
    refine swap_ant (.andL a (.rhd φ) (.rhd ψ) ?_)
    rw [Multiset.cons_swap]
    refine .wkL _ (.rhdL a b φ ?_)
    rw [Multiset.cons_swap]
    exact id_objForm φ _ _ b
  · refine .switchRhd1Inv (R := .rBlackRhd) (by simp) b a y ψ hb hbne' (.adjRhdBlackRhd a b ?_)
    refine swap_ant (.andL a (.rhd φ) (.rhd ψ) (.wkL _ (.rhdL a b ψ ?_)))
    rw [Multiset.cons_swap]
    exact id_objForm ψ _ _ b

/-- Derivability of every extension axiom schema `ax ∈ S` in $\mathbf{R.L}\Sigma$ over infinite
label sets. -/
theorem derive_extAxiom {S : Set ExtensionAxiom} {ax : ExtensionAxiom} (h : ax ∈ S)
    (a : ObjLbl) (φ : Formula PropVar) :
    RLDerives (FeatLbl := FeatLbl) S
      {.objForm a (ax.sequent φ).1} {.objForm a (ax.sequent φ).2} := by
  let e : Multiset (SeqItem ObjLbl FeatLbl PropVar) := 0
  cases ax with
  | boxRefl =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh (.objForm a (.box φ) ::ₘ e) 0
    refine .approxX x a φ hx (swap_ant (.extBoxRefl h a x (.boxL a x φ ?_)))
    rw [Multiset.cons_swap]
    exact id_featForm φ _ _ x
  | diaRefl =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    refine .switchXA x a φ (.dia φ) hx ?_
    obtain ⟨b, hb⟩ := Sequent.exists_objFresh (.featForm x (.dia φ) ::ₘ e) 0
    refine .approxA b x φ hb (swap_ant (.extDiaRefl h x b (.diaR x b φ ?_)))
    rw [Multiset.cons_swap]
    exact id_objForm φ _ _ b
  | boxDiaSymm =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh (.objForm a φ ::ₘ e) 0
    refine .boxR x a (.dia φ) hx (.adjBlackDiaBoxInv x a (.extBoxDiaSymm h x a (.diaR x a φ ?_)))
    exact swap_ant (id_objForm φ _ _ a)
  | diaBoxSymm =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    refine .switchXA x a (.dia (.box φ)) φ hx ?_
    obtain ⟨b, hb⟩ := Sequent.exists_objFresh (.featForm x φ ::ₘ e) 0
    refine .diaL b x (.box φ) hb (.extDiaBoxSymm h x b (.adjBlackDiaBox b x (.boxL b x φ ?_)))
    exact swap_ant (id_featForm φ _ _ x)
  | rhdSymm =>
    obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding (.objForm a φ ::ₘ e) 0 [a]
    refine .rhdR b a (.rhd φ) hb (by simpa using hbne) (.extRhdSymm h b a (.rhdL b a φ ?_))
    exact swap_ant (id_objForm φ _ _ a)
  | boxTrans =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh (.objForm a (.box φ) ::ₘ e) 0
    obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding (.objForm a (.box φ) ::ₘ e) 0 [a]
    obtain ⟨z, hz, hzx⟩ :=
      Sequent.exists_featFresh_avoiding (.featForm x φ ::ₘ .objForm a (.box φ) ::ₘ e) 0 [x]
    have hzx' : z ≠ x := by simpa using hzx
    have hbne' : b ≠ a := by simpa using hbne
    refine .boxR x a (.box φ) hx (.adjBlackDiaBoxInv x a ?_)
    refine .switchDia1 (R := .rBlackDia) (by simp) b a x (.box φ) hb hbne' ?_
    have hx' :
        Sequent.FeatFresh x (SeqItem.impRelXA .rBlackDia b a ::ₘ {.objForm a (.box φ)}) 0 := by
      simpa [e] using hx
    refine .boxR x b φ hx' ?_
    rw [Multiset.cons_swap]
    refine .pureSwitchJTInv (S₁ := .comp .iRel .rBlackDia) (S₂ := .rBox)
      (by simp) (by simp) z b (s₁ := .obj) a (s₂ := .feat) x hz id hzx' ?_
    refine .idJIR (T := .rBlackDia) (by simp) z (s := .obj) a ?_
    refine .adjBlackDiaBox a z (.extBoxTrans h a z x (swap_ant (.boxL a x φ ?_)))
    rw [Multiset.cons_swap]
    exact id_featForm φ _ _ x
  | diaTrans =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh (0 : Multiset (SeqItem ObjLbl FeatLbl PropVar)) 0
    refine .switchXA x a (.dia (.dia φ)) (.dia φ) hx ?_
    obtain ⟨b, hb⟩ := Sequent.exists_objFresh
      ({.featForm x (.dia φ)} : Multiset (SeqItem ObjLbl FeatLbl PropVar)) 0
    obtain ⟨y, hy, hyx⟩ := Sequent.exists_featFresh_avoiding
      ({.featForm x (.dia φ)} : Multiset (SeqItem ObjLbl FeatLbl PropVar)) 0 [x]
    obtain ⟨c, hc, hcb⟩ := Sequent.exists_objFresh_avoiding
      (.objForm b φ ::ₘ {.featForm x (.dia φ)} :
        Multiset (SeqItem ObjLbl FeatLbl PropVar)) 0 [b]
    have hyx' : y ≠ x := by simpa using hyx
    have hcb' : c ≠ b := by simpa using hcb
    refine .diaL b x (.dia φ) hb (.adjDiaBlackBoxInv b x ?_)
    refine .switchBox1Inv (R := .rBlackBox) (by simp) y x b (.dia φ) hy hyx' ?_
    have hb' :
        Sequent.ObjFresh b (SeqItem.impRelAX .rBlackBox y x ::ₘ {.featForm x (.dia φ)}) 0 := by
      simpa using hb
    refine .diaL b y φ hb' ?_
    rw [Multiset.cons_swap]
    refine .pureSwitchISInv (T := .comp .jRel .rBlackBox) (T' := .rDia)
      (by simp) (by simp) c y (s₁ := .feat) x (s₂ := .obj) b hc id hcb' ?_
    refine .idIJR (S₁ := .rBlackBox) (by simp) c (s := .feat) x ?_
    refine .adjDiaBlackBox x c (.extDiaTrans h x c b (swap_ant (.diaR x b φ ?_)))
    rw [Multiset.cons_swap]
    exact id_objForm φ _ _ b

/-- Syntactic completeness of $\mathbf{R.L}\Sigma$ with respect to $\mathbf{L}.\Sigma$: over any
infinite object and feature label types, every Hilbert-derivable sequent `DerivesExt S φ ψ` yields
a labelled derivation of `{a : φ} ⊢ {a : ψ}` in `RLDerives S`. -/
theorem complete_ext {S : Set ExtensionAxiom} {φ ψ : Formula PropVar}
    (h : DerivesExt S φ ψ) (a : ObjLbl) :
    RLDerives (FeatLbl := FeatLbl) S {.objForm a φ} {.objForm a ψ} := by
  let e : Multiset (SeqItem ObjLbl FeatLbl PropVar) := 0
  rw [derivesExt_iff] at h
  induction h generalizing a with
  | id φ => exact id_objForm φ 0 0 a
  | bot_le φ =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    exact .switchXA x a .bot φ hx (.botR _ _ x)
  | le_top φ => exact .topR _ _ a
  | le_or_left φ ψ =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    exact .switchXA x a φ (.or φ ψ) hx (.orR x φ ψ (id_featForm φ _ _ x))
  | le_or_right φ ψ =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    refine .switchXA x a ψ (.or φ ψ) hx (.orR x φ ψ ?_)
    rw [Multiset.cons_swap]
    exact id_featForm ψ _ _ x
  | and_le_left φ ψ => exact .andL a φ ψ (id_objForm φ _ _ a)
  | and_le_right φ ψ =>
    refine .andL a φ ψ ?_
    rw [Multiset.cons_swap]
    exact id_objForm ψ _ _ a
  | top_le_box_top =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh (.objForm a .top ::ₘ e) 0
    obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding (.objForm a .top ::ₘ e) 0 [a]
    exact .boxR x a .top hx (.adjBlackDiaBoxInv x a
      (.switchDia1 (R := .rBlackDia) (by simp) b a x .top hb (by simpa using hbne) (.topR _ _ b)))
  | dia_bot_le_bot =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    obtain ⟨y, hy, hyx⟩ := Sequent.exists_featFresh_avoiding e 0 [x]
    obtain ⟨b, hb⟩ := Sequent.exists_objFresh e 0
    exact .switchXA x a (.dia .bot) .bot hx (.wkL _ (.diaL b x .bot hb
      (.adjDiaBlackBoxInv b x (.switchBox1Inv (R := .rBlackBox) (by simp) y x b .bot hy
        (by simpa using hyx) (.botR _ _ y)))))
  | top_le_rhd_bot =>
    obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding (.objForm a .top ::ₘ e) 0 [a]
    obtain ⟨y, hy⟩ := Sequent.exists_featFresh (.objForm a .top ::ₘ e) 0
    exact .rhdR b a .bot hb (by simpa using hbne) (.adjRhdBlackRhdInv b a
      (.switchRhd1 (R := .rBlackRhd) (by simp) y b a .bot hy (.botR _ _ y)))
  | box_and φ ψ => exact derive_box_and a φ ψ
  | dia_or φ ψ => exact derive_dia_or a φ ψ
  | rhd_or φ ψ => exact derive_rhd_or a φ ψ
  | @extra φ' ψ' hs =>
    rcases hs with ⟨ax, hax, χ, hEq⟩
    have h1 : φ' = (ax.sequent χ).1 := congrArg Prod.fst hEq
    have h2 : ψ' = (ax.sequent χ).2 := congrArg Prod.snd hEq
    subst h1 h2
    exact derive_extAxiom hax a χ
  | trans _ _ ih₁ ih₂ => simpa using .cutObj a _ (ih₁ a) (ih₂ a)
  | subst p χ _ ih => simpa using (ih a).subst p χ
  | and_right _ _ ih₁ ih₂ => exact .andR a _ _ (ih₁ a) (ih₂ a)
  | or_left _ _ ih₁ ih₂ =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    exact .switchXA x a _ _ hx (.orL x _ _
      (.switchAX a x _ _ (Sequent.objFresh_zero_zero a) (ih₁ a))
      (.switchAX a x _ _ (Sequent.objFresh_zero_zero a) (ih₂ a)))
  | @box_mono φ' ψ' _ ih =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh (.objForm a (.box φ') ::ₘ e) 0
    exact .boxR x a ψ' hx (swap_ant (.boxL a x φ'
      (wk_singleton (.switchAX a x φ' ψ' (Sequent.objFresh_zero_zero a) (ih a)))))
  | @dia_mono φ' ψ' _ ih =>
    obtain ⟨x, hx⟩ := Sequent.exists_featFresh e 0
    obtain ⟨b, hb⟩ := Sequent.exists_objFresh (.featForm x (.dia ψ') ::ₘ e) 0
    exact .switchXA x a (.dia φ') (.dia ψ') hx
      (.diaL b x φ' hb (swap_ant (.diaR x b ψ' (wk_singleton (ih b)))))
  | @rhd_anti φ' ψ' _ ih =>
    obtain ⟨b, hb, hbne⟩ := Sequent.exists_objFresh_avoiding (.objForm a (.rhd ψ') ::ₘ e) 0 [a]
    exact .rhdR b a φ' hb (by simpa using hbne)
      (swap_ant (.rhdL a b ψ' (wk_singleton (ih b))))

/-- Syntactic completeness of the basic relational labelled calculus $\mathbf{R.L}$ with respect to
the basic non-distributive modal logic $\mathbf{L}$ over infinite label sets. -/
theorem complete_basic {φ ψ : Formula PropVar}
    (h : Derives (∅ : Set (Formula PropVar × Formula PropVar)) φ ψ) (a : ObjLbl) :
    RLBasicDerives (FeatLbl := FeatLbl) {.objForm a φ} {.objForm a ψ} := by
  refine complete_ext ?_ a
  rw [derivesExt_iff]
  exact Derives.mono (Set.empty_subset _) h

end SyntacticCompleteness

/-- Syntactic completeness of $\mathbf{R.L}\Sigma$ specialized to `ℕ` object and feature labels. -/
theorem complete_ext_nat {PropVar : Type w} {S : Set ExtensionAxiom} {φ ψ : Formula PropVar}
    (h : DerivesExt S φ ψ) (a : ℕ) :
    RLDerives (FeatLbl := ℕ) S {.objForm a φ} {.objForm a ψ} :=
  complete_ext h a

/-- Combined syntactic-completeness and semantic-soundness theorem for $\mathbf{R.L}\Sigma$: over
any infinite object and feature label types, $\mathbf{R.L}\Sigma$ derives every theorem of
$\mathbf{L}.\Sigma$ and every $\mathbf{R.L}\Sigma$-derivable formula sequent is valid on all
enriched formal contexts satisfying `S`. -/
theorem derivesExt_imp_and_validOnFrame {ObjLbl FeatLbl : Type u} [Infinite ObjLbl]
    [Infinite FeatLbl] {PropVar : Type w} (S : Set ExtensionAxiom) (a : ObjLbl)
    (φ ψ : Formula PropVar) :
    (DerivesExt S φ ψ → RLDerives (FeatLbl := FeatLbl) S {.objForm a φ} {.objForm a ψ}) ∧
      (RLDerives (FeatLbl := FeatLbl) S {.objForm a φ} {.objForm a ψ} →
        ∀ {A X : Type v} {F : EnrichedContext A X},
          (∀ ax ∈ S, F.SatisfiesExtAxiom ax) → F.ValidOnFrame φ ψ) :=
  ⟨fun h ↦ complete_ext h a, fun h _ _ _ hS ↦ h.validOnFrame hS⟩

end RLDerives

end Papers.arxiv_2401_10143
