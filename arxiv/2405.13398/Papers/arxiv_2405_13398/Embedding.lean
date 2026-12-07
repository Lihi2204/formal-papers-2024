module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Agent-Knowledge Logic for
   Alternative Epistemic Logic", arXiv:2405.13398, https://arxiv.org/abs/2405.13398, DOI:
   https://doi.org/10.4204/EPTCS.415.10. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13398.Defs

/-!
# Embedding Epistemic Logic into Agent-Knowledge Logic (Section 4)

This module formalizes Section 4 of Yuki Nishimura, *Agent-Knowledge Logic for Alternative
Epistemic Logic* (arXiv:2405.13398, EPTCS 415, 2024, pp. 77–92):

- **Definition 4.2** (`translate`): translation $T : \mathcal{L}_{\mathrm{EL}} \to
  \mathcal{L}_{\mathrm{AK}}$ given bijections `eP : PropVar ≃ PropK` and `eA : Agent ≃ NomA`.
- **Example 4.3** (`example_4_3`): concrete translation $T(K_i (p \land K_j \neg q))$.
- **Definition 4.4** (`inducedAKModel`): induced AK model $\mathcal{M}_{\mathrm{AK}}^\alpha$.
- **Lemma 4.5** (`lem_4_5_ELtoAK`): truth preservation from $\mathcal{M}_{\mathrm{EL}}$ to
  $\mathcal{M}_{\mathrm{AK}}^\alpha$.
- **Definition 4.6** (`inducedELModel`): induced EL model $\mathcal{M}_{\mathrm{EL}}^\beta$.
- **Lemma 4.7** (`lem_4_7_AKtoEL`): truth preservation from $\mathcal{M}_{\mathrm{AK}}$ to
  $\mathcal{M}_{\mathrm{EL}}^\beta$.
- **Theorem 4.1** (`thm_4_1_embed`): $\models_{\mathrm{EL}} \varphi \iff
  \models_{\mathrm{AK}} T(\varphi)$.
- **Proposition 4.8** (`prop_4_8_inducedAKModel`, `prop_4_8_inducedELModel`): preservation of
  reflexivity, seriality, symmetry, transitivity, and Euclideanness across the induced models.
-/

namespace Papers.arxiv_2405_13398

public section

universe u v uPA uPK uNA uNK w wA wK

/-! ### Definition 4.2 and Example 4.3: Translation $T$ -/

/-- Translation $T : \mathcal{L}_{\mathrm{EL}} \to \mathcal{L}_{\mathrm{AK}}$ induced by
bijections `eP : PropVar ≃ PropK` and `eA : Agent ≃ NomA` (Definition 4.2, `main.tex:365-374`). -/
def translate {Agent : Type u} {PropVar : Type v} {PropA : Type uPA} {PropK : Type uPK}
    {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) :
    ELFormula Agent PropVar → AKFormula PropA PropK NomA NomK
  | .var p => .varK (eP p)
  | .neg φ => .neg (translate eP eA φ)
  | .and φ ψ => .and (translate eP eA φ) (translate eP eA ψ)
  | .know i φ => .atA (eA i) (.boxK (translate eP eA φ))

@[simp] theorem translate_var {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (p : PropVar) :
    (translate (PropA := PropA) (NomK := NomK) eP eA (.var p)) = .varK (eP p) := by rfl

@[simp] theorem translate_neg {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (φ : ELFormula Agent PropVar) :
    (translate (PropA := PropA) (NomK := NomK) eP eA (.neg φ)) =
      .neg (translate eP eA φ) := by rfl

@[simp] theorem translate_and {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (φ ψ : ELFormula Agent PropVar) :
    (translate (PropA := PropA) (NomK := NomK) eP eA (.and φ ψ)) =
      .and (translate eP eA φ) (translate eP eA ψ) := by rfl

@[simp] theorem translate_know {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (i : Agent) (φ : ELFormula Agent PropVar) :
    (translate (PropA := PropA) (NomK := NomK) eP eA (.know i φ)) =
      .atA (eA i) (.boxK (translate eP eA φ)) := by rfl

/-- **Example 4.3** (`main.tex:376-382`):
$T(K_i (p \land K_j \neg q)) = @_{a_i} \Box_K (p_K \land @_{a_j} \Box_K \neg q_K)$. -/
theorem example_4_3 {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (i j : Agent) (p q : PropVar) :
    (translate (PropA := PropA) (NomK := NomK) eP eA
      (.know i (.and (.var p) (.know j (.neg (.var q)))))) =
      .atA (eA i) (.boxK (.and (.varK (eP p)) (.atA (eA j) (.boxK (.neg (.varK (eP q))))))) := by
  simp

/-! ### Definition 4.4 and Lemma 4.5: Induced AK Model $\mathcal{M}_{\mathrm{AK}}^\alpha$ -/

/-- Induced AK model $\mathcal{M}_{\mathrm{AK}}^\alpha = (\mathbf{A}, W, \emptyset,
(R_i)_{i \in \mathbf{A}}, V^\alpha)$ constructed from an EL model $\mathcal{M}_{\mathrm{EL}}$
and a base world `y₀ : M.World` (Definition 4.4, `main.tex:386-396`). Note that $V^\alpha(a) =
\{T^{-1}(a)\}$ via `nomValA := eA.symm`. -/
@[expose] def inducedAKModel {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK} [Nonempty Agent]
    (M : ELModel.{u, v, w} Agent PropVar)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (y₀ : M.World) :
    AKModel.{uPA, uPK, uNA, uNK, u, w} PropA PropK NomA NomK where
  WorldA := Agent
  WorldK := M.World
  nonemptyA := inferInstance
  nonemptyK := M.nonempty
  relA := fun _ => ∅
  relK := M.rel
  valA := fun _ => ∅
  valK := fun pK => M.val (eP.symm pK)
  nomValA := fun a => eA.symm a
  nomValK := fun _ => y₀

@[simp] theorem inducedAKModel_relK {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK} [Nonempty Agent]
    (M : ELModel.{u, v, w} Agent PropVar)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (y₀ : M.World) :
    (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).relK = M.rel := by rfl

@[simp] theorem inducedAKModel_valK {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK} [Nonempty Agent]
    (M : ELModel.{u, v, w} Agent PropVar)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (y₀ : M.World) (pK : PropK) :
    (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).valK pK =
      M.val (eP.symm pK) := by rfl

@[simp] theorem inducedAKModel_nomValA {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK} [Nonempty Agent]
    (M : ELModel.{u, v, w} Agent PropVar)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (y₀ : M.World) (a : NomA) :
    (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).nomValA a = eA.symm a := by rfl

/-- **Lemma 4.5** (`lemELtoAK`, `main.tex:400-428`): For any
$\varphi \in \mathcal{L}_{\mathrm{EL}}$, $w \in W$, and $i \in \mathbf{A}$,
$\mathcal{M}_{\mathrm{EL}}, w \models \varphi \iff \mathcal{M}_{\mathrm{AK}}^\alpha, (i, w)
\models T(\varphi)$. -/
theorem lem_4_5_ELtoAK {Agent : Type u} {PropVar : Type v} {PropA : Type uPA} {PropK : Type uPK}
    {NomA : Type uNA} {NomK : Type uNK} [Nonempty Agent]
    (M : ELModel.{u, v, w} Agent PropVar)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (y₀ : M.World)
    (φ : ELFormula Agent PropVar) (w : M.World) (i : Agent) :
    M.Satisfies w φ ↔
      (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).Satisfies
        (i, w) (translate eP eA φ) := by
  induction φ generalizing w i with
  | var p =>
    rw [ELModel.satisfies_var, translate_var,
      AKModel.satisfies_varK (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀) i w
        (eP p)]
    simp only [inducedAKModel_valK, Equiv.symm_apply_apply]
    rfl
  | neg ψ ih =>
    rw [ELModel.satisfies_neg, translate_neg,
      AKModel.satisfies_neg (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀) (i, w),
      ih w i]
  | and ψ χ ih₁ ih₂ =>
    rw [ELModel.satisfies_and, translate_and,
      AKModel.satisfies_and (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀) (i, w),
      ih₁ w i, ih₂ w i]
  | know j ψ ih =>
    rw [ELModel.satisfies_know, translate_know,
      AKModel.satisfies_atA (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀) i w,
      AKModel.satisfies_boxK (inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀)
        ((inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).nomValA (eA j)) w]
    simp only [inducedAKModel_nomValA, Equiv.symm_apply_apply, inducedAKModel_relK]
    exact forall₂_congr fun v _ => ih v j

/-! ### Definition 4.6 and Lemma 4.7: Induced EL Model $\mathcal{M}_{\mathrm{EL}}^\beta$ -/

/-- Induced EL model $\mathcal{M}_{\mathrm{EL}}^\beta = (W_K, (S_i^\beta)_{i \in \mathbf{A}},
V^\beta)$ constructed from an AK model $\mathcal{M}_{\mathrm{AK}}$ (Definition 4.6,
`main.tex:430-439`). -/
@[expose] def inducedELModel {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (M : AKModel.{uPA, uPK, uNA, uNK, wA, wK} PropA PropK NomA NomK)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) :
    ELModel.{u, v, wK} Agent PropVar where
  World := M.WorldK
  nonempty := M.nonemptyK
  rel := fun i => M.relK (M.nomValA (eA i))
  val := fun p => M.valK (eP p)

@[simp] theorem inducedELModel_rel {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (M : AKModel.{uPA, uPK, uNA, uNK, wA, wK} PropA PropK NomA NomK)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (i : Agent) :
    (inducedELModel M eP eA).rel i = M.relK (M.nomValA (eA i)) := by rfl

@[simp] theorem inducedELModel_val {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (M : AKModel.{uPA, uPK, uNA, uNK, wA, wK} PropA PropK NomA NomK)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (p : PropVar) :
    (inducedELModel M eP eA).val p = M.valK (eP p) := by rfl

/-- **Lemma 4.7** (`lemAKtoEL`, `main.tex:458-482`): For any
$\varphi \in \mathcal{L}_{\mathrm{EL}}$, $x \in W_A$, and $y \in W_K$,
$\mathcal{M}_{\mathrm{AK}}, (x, y) \models T(\varphi) \iff \mathcal{M}_{\mathrm{EL}}^\beta, y
\models \varphi$. -/
theorem lem_4_7_AKtoEL {Agent : Type u} {PropVar : Type v} {PropA : Type uPA} {PropK : Type uPK}
    {NomA : Type uNA} {NomK : Type uNK}
    (M : AKModel.{uPA, uPK, uNA, uNK, wA, wK} PropA PropK NomA NomK)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA)
    (φ : ELFormula Agent PropVar) (x : M.WorldA) (y : M.WorldK) :
    M.Satisfies (x, y) (translate eP eA φ) ↔ (inducedELModel M eP eA).Satisfies y φ := by
  induction φ generalizing x y with
  | var p =>
    rw [translate_var, AKModel.satisfies_varK, ELModel.satisfies_var (inducedELModel M eP eA) y p,
      inducedELModel_val]
    rfl
  | neg ψ ih =>
    rw [translate_neg, AKModel.satisfies_neg, ELModel.satisfies_neg (inducedELModel M eP eA) y,
      ih x y]
  | and ψ χ ih₁ ih₂ =>
    rw [translate_and, AKModel.satisfies_and, ELModel.satisfies_and (inducedELModel M eP eA) y,
      ih₁ x y, ih₂ x y]
  | know j ψ ih =>
    rw [translate_know, AKModel.satisfies_atA, AKModel.satisfies_boxK,
      ELModel.satisfies_know (inducedELModel M eP eA) y, inducedELModel_rel]
    exact forall₂_congr fun z _ => ih (M.nomValA (eA j)) z

/-! ### Theorem 4.1: Embedding Epistemic Logic into Agent-Knowledge Logic -/

/-- Universe-lifted variant of Theorem 4.1 allowing arbitrary agent-world universe `max u wA`. -/
theorem thm_4_1_embed_lift {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (φ : ELFormula Agent PropVar) :
    ValidEL.{u, v, w} φ ↔
      ValidAK.{uPA, uPK, uNA, uNK, max u wA, w}
        (translate (PropA := PropA) (NomK := NomK) eP eA φ) := by
  rw [validEL_iff, validAK_iff]
  constructor
  · intro hEL M x y
    exact (lem_4_7_AKtoEL M eP eA φ x y).2 (hEL (inducedELModel M eP eA) y)
  · intro hAK M w
    by_cases hne : Nonempty Agent
    · obtain ⟨i⟩ := hne
      let M' : AKModel.{uPA, uPK, uNA, uNK, max u wA, w} PropA PropK NomA NomK :=
        { WorldA := ULift.{wA} Agent
          WorldK := M.World
          nonemptyA := ⟨ULift.up i⟩
          nonemptyK := M.nonempty
          relA := fun _ => ∅
          relK := fun x => M.rel x.down
          valA := fun _ => ∅
          valK := fun pK => M.val (eP.symm pK)
          nomValA := fun a => ULift.up (eA.symm a)
          nomValK := fun _ => w }
      have hsat := (lem_4_7_AKtoEL M' eP eA φ (ULift.up i) w).1 (hAK M' (ULift.up i) w)
      have hiff : ∀ ψ (v : M.World),
          (inducedELModel M' eP eA).Satisfies v ψ ↔ M.Satisfies v ψ := by
        intro ψ
        induction ψ with
        | var p =>
          intro v
          rw [ELModel.satisfies_var (inducedELModel M' eP eA) v p, ELModel.satisfies_var]
          simp only [inducedELModel_val, M', Equiv.symm_apply_apply]
          rfl
        | neg χ ih =>
          intro v
          rw [ELModel.satisfies_neg (inducedELModel M' eP eA) v, ELModel.satisfies_neg, ih v]
        | and χ₁ χ₂ ih₁ ih₂ =>
          intro v
          rw [ELModel.satisfies_and (inducedELModel M' eP eA) v, ELModel.satisfies_and, ih₁ v,
            ih₂ v]
        | know j χ ih =>
          intro v
          rw [ELModel.satisfies_know (inducedELModel M' eP eA) v, ELModel.satisfies_know,
            inducedELModel_rel]
          simp only [M', Equiv.symm_apply_apply]
          exact forall₂_congr fun u _ => ih u
      exact (hiff φ w).1 hsat
    · let M' : AKModel.{uPA, uPK, uNA, uNK, max u wA, w} PropA PropK NomA NomK :=
        { WorldA := PUnit.{max u wA + 1}
          WorldK := M.World
          nonemptyA := ⟨PUnit.unit⟩
          nonemptyK := M.nonempty
          relA := fun _ => ∅
          relK := fun _ => ∅
          valA := fun _ => ∅
          valK := fun pK => M.val (eP.symm pK)
          nomValA := fun a => False.elim (hne ⟨eA.symm a⟩)
          nomValK := fun _ => w }
      have hsat := (lem_4_7_AKtoEL M' eP eA φ PUnit.unit w).1 (hAK M' PUnit.unit w)
      have hiff : ∀ ψ (v : M.World),
          (inducedELModel M' eP eA).Satisfies v ψ ↔ M.Satisfies v ψ := by
        intro ψ
        induction ψ with
        | var p =>
          intro v
          rw [ELModel.satisfies_var (inducedELModel M' eP eA) v p, ELModel.satisfies_var]
          simp only [inducedELModel_val, M', Equiv.symm_apply_apply]
          rfl
        | neg χ ih =>
          intro v
          rw [ELModel.satisfies_neg (inducedELModel M' eP eA) v, ELModel.satisfies_neg, ih v]
        | and χ₁ χ₂ ih₁ ih₂ =>
          intro v
          rw [ELModel.satisfies_and (inducedELModel M' eP eA) v, ELModel.satisfies_and, ih₁ v,
            ih₂ v]
        | know j _ _ => exact False.elim (hne ⟨j⟩)
      exact (hiff φ w).1 hsat

/-- **Theorem 4.1** (`thmembed`, `main.tex:355-361`, proof `main.tex:486-488`): For every
epistemic formula $\varphi \in \mathcal{L}_{\mathrm{EL}}$,
$\models_{\mathrm{EL}} \varphi \iff \models_{\mathrm{AK}} T(\varphi)$. -/
theorem thm_4_1_embed {Agent : Type u} {PropVar : Type v} {PropA : Type uPA} {PropK : Type uPK}
    {NomA : Type uNA} {NomK : Type uNK}
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (φ : ELFormula Agent PropVar) :
    ValidEL.{u, v, w} φ ↔
      ValidAK.{uPA, uPK, uNA, uNK, u, w} (translate (PropA := PropA) (NomK := NomK) eP eA φ) :=
  thm_4_1_embed_lift.{u, v, uPA, uPK, uNA, uNK, w, u} eP eA φ

/-! ### Proposition 4.8: Preservation of Relational Frame Properties -/

/-- Reflexivity of a binary relation `R : SetRel W W`. -/
def IsRelRefl {W : Type w} (R : SetRel W W) : Prop :=
  ∀ x : W, (x, x) ∈ R

/-- Seriality of a binary relation `R : SetRel W W`. -/
def IsRelSerial {W : Type w} (R : SetRel W W) : Prop :=
  ∀ x : W, ∃ y : W, (x, y) ∈ R

/-- Symmetry of a binary relation `R : SetRel W W`. -/
def IsRelSymm {W : Type w} (R : SetRel W W) : Prop :=
  ∀ {x y : W}, (x, y) ∈ R → (y, x) ∈ R

/-- Transitivity of a binary relation `R : SetRel W W`. -/
def IsRelTrans {W : Type w} (R : SetRel W W) : Prop :=
  ∀ {x y z : W}, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∈ R

/-- Euclideanness of a binary relation `R : SetRel W W`. -/
def IsRelEuclidean {W : Type w} (R : SetRel W W) : Prop :=
  ∀ {x y z : W}, (x, y) ∈ R → (x, z) ∈ R → (y, z) ∈ R

/-- **Proposition 4.8(i)** (`main.tex:492-501`): For every $i \in \mathbf{A}$, if $R_i$ in
$\mathcal{M}_{\mathrm{EL}}$ is reflexive, serial, symmetric, transitive, or Euclidean, then so is
the corresponding relation $(R_i)$ in $\mathcal{M}_{\mathrm{AK}}^\alpha$. -/
theorem prop_4_8_inducedAKModel {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK} [Nonempty Agent]
    (M : ELModel.{u, v, w} Agent PropVar)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (y₀ : M.World) (i : Agent) :
    (IsRelRefl (M.rel i) →
        IsRelRefl ((inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).relK i)) ∧
    (IsRelSerial (M.rel i) →
        IsRelSerial ((inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).relK i)) ∧
    (IsRelSymm (M.rel i) →
        IsRelSymm ((inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).relK i)) ∧
    (IsRelTrans (M.rel i) →
        IsRelTrans ((inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).relK i)) ∧
    (IsRelEuclidean (M.rel i) →
        IsRelEuclidean ((inducedAKModel (PropA := PropA) (NomK := NomK) M eP eA y₀).relK i)) := by
  exact ⟨id, id, id, id, id⟩

/-- **Proposition 4.8(ii)** (`main.tex:492-501`): If every $S_x$ in $\mathcal{M}_{\mathrm{AK}}$
is reflexive, serial, symmetric, transitive, or Euclidean, then so is every $S_i^\beta$ in
$\mathcal{M}_{\mathrm{EL}}^\beta$. -/
theorem prop_4_8_inducedELModel {Agent : Type u} {PropVar : Type v} {PropA : Type uPA}
    {PropK : Type uPK} {NomA : Type uNA} {NomK : Type uNK}
    (M : AKModel.{uPA, uPK, uNA, uNK, wA, wK} PropA PropK NomA NomK)
    (eP : PropVar ≃ PropK) (eA : Agent ≃ NomA) (i : Agent) :
    ((∀ x, IsRelRefl (M.relK x)) → IsRelRefl ((inducedELModel M eP eA).rel i)) ∧
    ((∀ x, IsRelSerial (M.relK x)) → IsRelSerial ((inducedELModel M eP eA).rel i)) ∧
    ((∀ x, IsRelSymm (M.relK x)) → IsRelSymm ((inducedELModel M eP eA).rel i)) ∧
    ((∀ x, IsRelTrans (M.relK x)) → IsRelTrans ((inducedELModel M eP eA).rel i)) ∧
    ((∀ x, IsRelEuclidean (M.relK x)) → IsRelEuclidean ((inducedELModel M eP eA).rel i)) := by
  exact ⟨fun h => h _, fun h => h _, fun h => h _, fun h => h _, fun h => h _⟩

end

end Papers.arxiv_2405_13398
