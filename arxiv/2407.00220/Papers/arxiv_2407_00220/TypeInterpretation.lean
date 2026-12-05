module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00220.FunctionSpaceLimits
public import Papers.arxiv_2407_00220.Judgements

/-!
# Type Interpretations, Polarity Predecessors, and Stage Term Evaluation

This module formalizes Section 3.2 and Definition `\label{facttermdef}` of
Section 3.3 of Matthias Eberl, *A Reflection Principle for Potential
Infinite Models of Type Theory* (`arXiv:2407.00220v1`), constructing the singleton-indexed Boolean
factor system and factor limit, interpretations of simple types as pairs of factor systems and
factor limits, the polarity predecessor lemma for positive and negative types, and stage-indexed
factor-system evaluation of state judgement derivations.

## Main declarations

- `boolFactorSystem`, `boolFactorSystem_isStandard`, `boolFactorSystem_isDirect`,
  `boolFactorSystem_isInverse`, `unitPotentialFilter`, `boolFactorTarget`, `bool_isPrefactorLimit`,
  `bool_isFactorLimit`: the singleton-indexed classical Boolean factor system and factor limit.
- `TypeInterpretation`, `TypeInterpretation.sys`, `TypeInterpretation.lim`,
  `TypeInterpretation.lim_isFactorLimit`, `TypeInterpretation.boolSys_isStandard`,
  `TypeInterpretation.boolSys_isInverse`: interpretations of simple types satisfying Clauses 1–3 of
  Definition `\label{typedef}` and Condition `(D)`, with structural recursion on `Ty Base`.
- `embpmaplem_pos`, `embpmaplem_neg`: directness/inverseness and embedding/projection preservation
  of limit-to-stage predecessors on positive and negative types (Lemma `\label{embpmaplem}`).
- `StageEnv`, `StageEnv.getAt`, `StageEnvConsistent`, `evalState`, `evalState_map_consistent`,
  `evalState_var_pos`, `evalState_var_neg`, `evalState_app`, `evalState_lam_apply`: `C`-environments
  and stage-indexed factor-system term evaluation preserving environment consistency
  (Definition `\label{facttermdef}`).

## Source correspondence

- Definition `\label{typedef}` (Clause 2): `boolFactorSystem`, `boolFactorSystem_isStandard`,
  `boolFactorSystem_isDirect`, `boolFactorSystem_isInverse`, `unitPotentialFilter`,
  `boolFactorTarget`, `bool_isFactorLimit`.
- Section 3.2, Definition `\label{typedef}` and following limit remark:
  `TypeInterpretation`, `TypeInterpretation.sys`, `TypeInterpretation.lim`,
  `TypeInterpretation.lim_isFactorLimit`, `TypeInterpretation.boolSys_isStandard`,
  `TypeInterpretation.boolSys_isInverse`.
- Lemma `\label{embpmaplem}`: `embpmaplem_pos`, `embpmaplem_neg`.
- Definition `\label{facttermdef}`: `StageEnv`, `StageEnv.getAt`, `StageEnvConsistent`,
  `evalState`, `evalState_map_consistent`, `evalState_var_pos`, `evalState_var_neg`,
  `evalState_app`, `evalState_lam_apply`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe u v w w₂

/-! ### Boolean Factor System and Limit (Clause 2 of Definition `\label{typedef}`) -/

/-- Singleton-indexed classical Boolean factor system `𝔹_{⋆}` with stage carrier `Bool`, equality
predecessor relation `b' = b`, and identity embeddings and projections. -/
@[reducible]
def boolFactorSystem : FactorSystem.{u, 0} PUnit.{u + 1} where
  carrier _ := Bool
  pmap _ b' b := b' = b
  pmap_refl _ _ := rfl
  consistent_iff_pmap _ b' b :=
    ⟨fun ⟨_, _, _, c, hc₁, hc₂⟩ ↦ hc₁.symm.trans hc₂,
     fun hp ↦ ⟨PUnit.unit, trivial, trivial, b', rfl, hp⟩⟩
  emb :=
    { emb := fun _ ↦ id
      map_consistent := by
        rintro _ _ _ _ _ ⟨_, _, _, c, hc₁, hc₂⟩
        exact ⟨PUnit.unit, trivial, trivial, c, hc₁, hc₂⟩
      emb_refl := fun _ b ↦ ⟨PUnit.unit, trivial, trivial, b, rfl, rfl⟩
      emb_trans := fun _ _ b ↦ ⟨PUnit.unit, trivial, trivial, b, rfl, rfl⟩ }
  proj :=
    { proj := fun _ ↦ id
      map_consistent := by
        rintro _ _ _ _ _ ⟨_, _, _, c, hc₁, hc₂⟩
        exact ⟨PUnit.unit, trivial, trivial, c, hc₁, hc₂⟩
      proj_refl := fun _ b ↦ ⟨PUnit.unit, trivial, trivial, b, rfl, rfl⟩
      proj_trans := fun _ _ b ↦ ⟨PUnit.unit, trivial, trivial, b, rfl, rfl⟩ }
  coherent_emb _ _ _ _ hp := hp
  coherent_proj _ _ _ _ hp := hp
  emb_proj_pair _ b := ⟨PUnit.unit, trivial, trivial, b, rfl, rfl⟩

/-- `boolFactorSystem` satisfies the standard partial-function condition `(Fun)`. -/
theorem boolFactorSystem_isStandard : boolFactorSystem.{u}.IsStandard :=
  fun _ a b ↦ ⟨boolFactorSystem.{u}.consistent_self_iff_pmap a b, Iff.rfl⟩

/-- `boolFactorSystem` is a direct factor system. -/
theorem boolFactorSystem_isDirect : IsDirect boolFactorSystem.{u}.toPrefactorWithEmb :=
  fun _ b' b ↦ (boolFactorSystem.{u}.consistent_self_iff_pmap b' b).symm

/-- `boolFactorSystem` is an inverse factor system. -/
theorem boolFactorSystem_isInverse : IsInverse boolFactorSystem.{u}.toPrefactorWithProj :=
  fun _ b' b ↦ (boolFactorSystem.{u}.consistent_self_iff_pmap b' b).symm

/-- Canonical stage potential filter on the singleton index preorder `PUnit`. -/
def unitPotentialFilter : PotentialFilter PUnit.{u + 1} :=
  atTopPotentialFilter PUnit.{u + 1}

theorem mem_unitPotentialFilter_iff {H : Set PUnit.{u + 1}} :
    H ∈ unitPotentialFilter.{u} ↔ PUnit.unit ∈ H := by
  change H ∈ (Filter.atTop : Filter PUnit.{u + 1}) ↔ PUnit.unit ∈ H
  rw [Filter.mem_atTop_sets]
  exact ⟨fun ⟨_, ha⟩ ↦ ha PUnit.unit trivial,
    fun h ↦ ⟨PUnit.unit, fun x _ ↦ Subsingleton.elim PUnit.unit x ▸ h⟩⟩

@[simp]
theorem mem_unitPotentialFilter_filter_iff {H : Set PUnit.{u + 1}} :
    H ∈ unitPotentialFilter.{u}.filter ↔ PUnit.unit ∈ H :=
  mem_unitPotentialFilter_iff

/-- Classical Boolean prefactor target `Bool` over `boolFactorSystem` (`pmap b _ b' := b = b'`). -/
@[reducible]
def boolPrefactorTarget :
    PrefactorTarget.{u, 0, 0} boolFactorSystem.{u}.toPrefactorSystem unitPotentialFilter.{u} where
  carrier := Bool
  pmap b _ b' := b = b'
  definedSet_mem b := mem_unitPotentialFilter_iff.mpr ⟨b, rfl⟩
  pmap_of_pmap := by rintro _ _ _ _ _ _ hb' hb; exact hb'.symm.trans hb

/-- Classical Boolean factor target `Bool` over `boolFactorSystem` with `Emb _ := id` and
`Proj _ := id`. -/
@[reducible]
def boolFactorTarget : FactorTarget.{u, 0, 0} boolFactorSystem.{u} unitPotentialFilter.{u} where
  toPrefactorTarget := boolPrefactorTarget.{u}
  Emb _ := id
  Proj _ := id
  Emb_consistent {_ _ _} hab := (boolFactorSystem_isStandard.{u}.consistent_iff_eq).mp hab
  Emb_emb _ _ := rfl
  pmap_Emb := by rintro _ _ _ _ _ hp; exact hp
  Proj_proj _ b := boolFactorSystem.{u}.consistent_refl b
  pmap_Proj := by rintro _ _ _ _ _ hp; exact hp
  Proj_Emb_pair _ b := boolFactorSystem.{u}.consistent_refl b

/-- `boolPrefactorTarget` is a prefactor limit of `boolFactorSystem` against targets in any
universe `w₂`. -/
theorem bool_isPrefactorLimit : IsPrefactorLimit.{u, 0, 0, w₂} boolPrefactorTarget.{u} := by
  intro N
  classical
  have hex : ∀ x : N.carrier, ∃ b : Bool, N.pmap x PUnit.unit b := fun x ↦ by
    obtain ⟨u₀, b, hb⟩ := unitPotentialFilter.{u}.nonempty_of_mem (N.definedSet_mem x)
    exact ⟨b, Subsingleton.elim u₀ PUnit.unit ▸ hb⟩
  refine ⟨fun x ↦ (hex x).choose, fun x _ _ hxb ↦
    N.pmap_of_pmap trivial (hex x).choose_spec hxb,
    fun Ψ hΨ ↦ funext fun x ↦ hΨ x PUnit.unit (hex x).choose (hex x).choose_spec⟩

/-- `boolFactorTarget` is a factor limit of `boolFactorSystem` against factor targets in any
universe `w₂`. -/
theorem bool_isFactorLimit : IsFactorLimit.{u, 0, 0, w₂} boolFactorTarget.{u} :=
  fun K ↦ bool_isPrefactorLimit.{u, w₂} K.toPrefactorTarget

/-! ### Type Interpretations (Section 3.2, Definition `\label{typedef}`) -/

/-- An interpretation `⟦ ⟧` of simple types over base types `Base` with distinguished proposition
base type `boolTy`, assigning direct factor systems and factor limits to base types, a singleton-
indexed Boolean interpretation to `boolTy`, Condition `(D)` stage filters to all types, and
function-space factor systems and limits recursively on arrow types. -/
structure TypeInterpretation (Base : Type u) (boolTy : Base) :
    Type (max u (v + 1) (w + 1)) where
  /-- Stage index type `I_ι` assigned to each base type `ι`. -/
  baseIdx : Base → Type v
  /-- Preorder on each base stage index type `I_ι`. -/
  preorder_baseIdx : ∀ ι : Base, Preorder (baseIdx ι)
  /-- Nonemptiness of each base stage index type `I_ι`. -/
  nonempty_baseIdx : ∀ ι : Base, Nonempty (baseIdx ι)
  /-- Directedness of each base stage index preorder `I_ι`. -/
  directed_baseIdx : ∀ ι : Base, @IsDirected (baseIdx ι) (preorder_baseIdx ι).le
  /-- Singleton stage index condition on `I_{prop}`. -/
  subsingleton_boolIdx : Subsingleton (baseIdx boolTy)
  /-- Factor system `(⟦ι⟧_i)_{i ∈ I_ι}` assigned to each base type `ι`. -/
  baseSys : ∀ ι : Base, @FactorSystem.{v, w} (baseIdx ι) (preorder_baseIdx ι)
  /-- Clause 1: every base factor system `baseSys ι` is direct. -/
  baseSys_isDirect : ∀ ι : Base,
    @IsDirect (baseIdx ι) (preorder_baseIdx ι)
      (@FactorSystem.toPrefactorWithEmb (baseIdx ι) (preorder_baseIdx ι) (baseSys ι))
  /-- Potential infinite stage filter `D(I_ρ)` at each simple type `ρ`. -/
  filter : ∀ ρ : Ty Base,
    @PotentialFilter (TyIdx baseIdx ρ) (@instPreorderTyIdx Base baseIdx preorder_baseIdx ρ)
  /-- Stage-filter application compatibility Condition `(D)` across all arrow types `ρ → σ`. -/
  filter_condD : ∀ ρ σ : Ty Base,
    @ConditionD (TyIdx baseIdx ρ) (TyIdx baseIdx σ)
      (@instPreorderTyIdx Base baseIdx preorder_baseIdx ρ)
      (@instPreorderTyIdx Base baseIdx preorder_baseIdx σ)
      (filter (.arr ρ σ)) (filter ρ) (filter σ)
  /-- Factor limit target `⟦ι⟧` assigned to each base type `ι`. -/
  baseLim : ∀ ι : Base,
    @FactorTarget.{v, w, w} (baseIdx ι) (preorder_baseIdx ι) (baseSys ι) (filter (.base ι))
  /-- Universal factor-limit property of each base target `baseLim ι`. -/
  baseLim_isLimit : ∀ ι : Base,
    @IsFactorLimit.{v, w, w, max v w} (baseIdx ι) (preorder_baseIdx ι)
      (baseSys ι) (filter (.base ι)) (baseLim ι)
  /-- Clause 2 (stage part): equivalence `⟦prop⟧_i ≃ Bool` at each stage `i ∈ I_{prop}`. -/
  boolStageEquiv : ∀ i : baseIdx boolTy, (baseSys boolTy).carrier i ≃ Bool
  /-- Clause 2 (limit part): equivalence `⟦prop⟧ ≃ Bool` on the limit carrier of `boolTy`. -/
  boolLimEquiv : (baseLim boolTy).carrier ≃ Bool
  /-- Clause 2 (predecessor part): `A ↦ a` on `boolTy` coincides with Boolean equality. -/
  boolLim_pmap_iff : ∀ (A : (baseLim boolTy).carrier) (i : baseIdx boolTy)
    (a : (baseSys boolTy).carrier i),
    (baseLim boolTy).pmap A i a ↔ boolLimEquiv A = boolStageEquiv i a

namespace TypeInterpretation

variable {Base : Type u} {boolTy : Base}

/-- Preorder instance on `M.baseIdx ι` from `M.preorder_baseIdx`. -/
instance instPreorderBaseIdx (M : TypeInterpretation.{u, v, w} Base boolTy) (ι : Base) :
    Preorder (M.baseIdx ι) :=
  M.preorder_baseIdx ι

/-- Nonemptiness instance on `M.baseIdx ι` from `M.nonempty_baseIdx`. -/
instance instNonemptyBaseIdx (M : TypeInterpretation.{u, v, w} Base boolTy) (ι : Base) :
    Nonempty (M.baseIdx ι) :=
  M.nonempty_baseIdx ι

/-- Directedness instance on `M.baseIdx ι` from `M.directed_baseIdx`. -/
instance instIsDirectedBaseIdx (M : TypeInterpretation.{u, v, w} Base boolTy) (ι : Base) :
    IsDirected (M.baseIdx ι) (· ≤ ·) :=
  M.directed_baseIdx ι

/-- Subsingleton instance on `M.baseIdx boolTy` from `M.subsingleton_boolIdx`. -/
instance instSubsingletonBoolIdx (M : TypeInterpretation.{u, v, w} Base boolTy) :
    Subsingleton (M.baseIdx boolTy) :=
  M.subsingleton_boolIdx

/-- Factor system `(⟦ρ⟧_i)_{i ∈ I_ρ}` interpreting a simple type `ρ` by structural recursion. -/
@[reducible]
def sys (M : TypeInterpretation.{u, v, w} Base boolTy) :
    (ρ : Ty Base) → FactorSystem.{v, w} (TyIdx M.baseIdx ρ)
  | .base ι => M.baseSys ι
  | .arr ρ σ => funSpaceFactorSystem (M.sys ρ) (M.sys σ)

theorem sys_base (M : TypeInterpretation.{u, v, w} Base boolTy) (ι : Base) :
    M.sys (.base ι) = M.baseSys ι := rfl

theorem sys_arr (M : TypeInterpretation.{u, v, w} Base boolTy) (ρ σ : Ty Base) :
    M.sys (.arr ρ σ) = funSpaceFactorSystem (M.sys ρ) (M.sys σ) := rfl

/-- Factor target `⟦ρ⟧` interpreting the limit of a simple type `ρ` by structural recursion. -/
@[reducible]
noncomputable def lim (M : TypeInterpretation.{u, v, w} Base boolTy) :
    (ρ : Ty Base) → FactorTarget.{v, w, w} (M.sys ρ) (M.filter ρ)
  | .base ι => M.baseLim ι
  | .arr ρ σ => dFunFactorTarget (M.lim ρ) (M.lim σ) (M.filter (.arr ρ σ))

theorem lim_base (M : TypeInterpretation.{u, v, w} Base boolTy) (ι : Base) :
    M.lim (.base ι) = M.baseLim ι := rfl

theorem lim_arr (M : TypeInterpretation.{u, v, w} Base boolTy) (ρ σ : Ty Base) :
    M.lim (.arr ρ σ) = dFunFactorTarget (M.lim ρ) (M.lim σ) (M.filter (.arr ρ σ)) := rfl

/-- Every type interpretation target `M.lim ρ` is a factor limit of `M.sys ρ` over `M.filter ρ`,
proved recursively from `M.baseLim_isLimit` and `dFun_isFactorLimit` under `M.filter_condD`. -/
theorem lim_isFactorLimit (M : TypeInterpretation.{u, v, w} Base boolTy) :
    ∀ ρ : Ty Base, IsFactorLimit.{v, w, w, max v w} (M.lim ρ)
  | .base ι => M.baseLim_isLimit ι
  | .arr ρ σ => dFun_isFactorLimit (M.lim ρ) (M.lim σ) (M.filter_condD ρ σ) (M.lim_isFactorLimit σ)

/-- The Boolean base factor system `M.baseSys boolTy` satisfies standardness `(Fun)`. -/
theorem boolSys_isStandard (M : TypeInterpretation.{u, v, w} Base boolTy) :
    (M.baseSys boolTy).IsStandard := by
  let S := M.baseSys boolTy
  let L := M.baseLim boolTy
  intro i a b
  refine ⟨S.consistent_self_iff_pmap a b, ⟨fun hp ↦ ?_, fun hab ↦ hab ▸ S.pmap_refl i a⟩⟩
  have ha : L.pmap (L.Emb i a) i a := L.pmap_Emb (le_refl i) (S.pmap_refl i a)
  have hb : L.pmap (L.Emb i a) i b := L.pmap_Emb (le_refl i) hp
  have eq_a := (M.boolLim_pmap_iff (L.Emb i a) i a).mp ha
  have eq_b := (M.boolLim_pmap_iff (L.Emb i a) i b).mp hb
  exact (M.boolStageEquiv i).injective (eq_a.symm.trans eq_b)

/-- The Boolean base factor system `M.baseSys boolTy` is an inverse factor system. -/
theorem boolSys_isInverse (M : TypeInterpretation.{u, v, w} Base boolTy) :
    IsInverse (M.baseSys boolTy).toPrefactorWithProj := by
  let S := M.baseSys boolTy
  intro i i' h a' a
  obtain rfl : i = i' := Subsingleton.elim i i'
  have hpr : S.Consistent (S.proj.proj h a') a' := S.proj.proj_refl i a'
  exact (S.consistent_self_iff_pmap a' a).symm.trans
    ⟨fun hc ↦ S.consistent_trans_self hpr hc,
     fun hc ↦ S.consistent_trans_self (S.consistent_symm hpr) hc⟩

end TypeInterpretation

/-! ### Polarity Predecessor Lemma -/

section PolarityLemma

variable {Base : Type u} {boolTy : Base} (M : TypeInterpretation.{u, v, w} Base boolTy)

private theorem sys_isDirect_and_isInverse :
    ∀ ρ : Ty Base,
      (IsPos boolTy ρ → IsDirect (M.sys ρ).toPrefactorWithEmb) ∧
      (IsNeg boolTy ρ → IsInverse (M.sys ρ).toPrefactorWithProj)
  | .base ι =>
    ⟨fun _ ↦ M.baseSys_isDirect ι,
     fun hneg ↦ by
       obtain rfl : ι = boolTy := (isNeg_base_iff boolTy ι).mp hneg
       exact M.boolSys_isInverse⟩
  | .arr ρ σ =>
    let ihρ := sys_isDirect_and_isInverse ρ
    let ihσ := sys_isDirect_and_isInverse σ
    ⟨fun hpos ↦ by
       obtain ⟨hρ, hσ⟩ := (isPos_arr_iff boolTy ρ σ).mp hpos
       exact funSpace_isDirect (M.sys ρ) (M.sys σ) (ihρ.2 hρ) (ihσ.1 hσ),
     fun hneg ↦ by
       obtain ⟨hρ, hσ⟩ := (isNeg_arr_iff boolTy ρ σ).mp hneg
       exact funSpace_isInverse (M.sys ρ) (M.sys σ) (ihρ.1 hρ) (ihσ.2 hσ)⟩

/-- Positive case of the polarity predecessor lemma: if `ρ ∈ Typ⁺`, then `M.sys ρ` is direct and
`a ↦ a_i` implies `a ↦ emb_{i, i'}(a_i)` for `i ≤ i'`. -/
theorem embpmaplem_pos {ρ : Ty Base} (hpos : IsPos boolTy ρ) :
    IsDirect (M.sys ρ).toPrefactorWithEmb ∧
      ∀ {i i' : TyIdx M.baseIdx ρ} (h : i ≤ i')
        {a : (M.lim ρ).carrier} {a_i : (M.sys ρ).carrier i},
        (M.lim ρ).pmap a i a_i → (M.lim ρ).pmap a i' ((M.sys ρ).emb.emb h a_i) := by
  have hdir : IsDirect (M.sys ρ).toPrefactorWithEmb := (sys_isDirect_and_isInverse M ρ).1 hpos
  refine ⟨hdir, fun {i i'} h {a a_i} hp ↦ ?_⟩
  have hcomp_dir : IsDirect (compactifyFactorSystem (M.lim ρ)).toPrefactorWithEmb :=
    compactify_isDirect_of_isFactorLimit (M.lim ρ) hdir (M.lim_isFactorLimit ρ)
  exact pmap_emb_of_isDirect (i := (i : WithTop (TyIdx M.baseIdx ρ)))
    (i' := (i' : WithTop (TyIdx M.baseIdx ρ))) (i'' := ⊤) hcomp_dir
    (WithTop.coe_le_coe.mpr h) le_top
    (a'' := (⟨a⟩ : (compactifyFactorSystem (M.lim ρ)).carrier ⊤))
    (a := (⟨a_i⟩ : (compactifyFactorSystem (M.lim ρ)).carrier i)) hp

/-- Negative case of the polarity predecessor lemma: if `ρ ∈ Typ⁻`, then `M.sys ρ` is inverse and
`a ↦ a_{i'}` implies `a ↦ proj_{i', i}(a_{i'})` for `i ≤ i'`. -/
theorem embpmaplem_neg {ρ : Ty Base} (hneg : IsNeg boolTy ρ) :
    IsInverse (M.sys ρ).toPrefactorWithProj ∧
      ∀ {i i' : TyIdx M.baseIdx ρ} (h : i ≤ i')
        {a : (M.lim ρ).carrier} {a' : (M.sys ρ).carrier i'},
        (M.lim ρ).pmap a i' a' → (M.lim ρ).pmap a i ((M.sys ρ).proj.proj h a') := by
  have hinv : IsInverse (M.sys ρ).toPrefactorWithProj := (sys_isDirect_and_isInverse M ρ).2 hneg
  refine ⟨hinv, fun {i i'} h {a a'} hp ↦ ?_⟩
  have hcomp_inv : IsInverse (compactifyFactorSystem (M.lim ρ)).toPrefactorWithProj :=
    compactify_isInverse_of_isFactorLimit (M.lim ρ) hinv (M.lim_isFactorLimit ρ)
  exact pmap_proj_of_isInverse (i := (i : WithTop (TyIdx M.baseIdx ρ)))
    (i' := (i' : WithTop (TyIdx M.baseIdx ρ))) (i'' := ⊤) hcomp_inv
    (WithTop.coe_le_coe.mpr h) le_top
    (a'' := (⟨a⟩ : (compactifyFactorSystem (M.lim ρ)).carrier ⊤))
    (a' := (⟨a'⟩ : (compactifyFactorSystem (M.lim ρ)).carrier i')) hp

end PolarityLemma

/-! ### Stage Environments and Factor-System Term Evaluation -/

section StageEvaluation

variable {Base : Type u} {boolTy : Base} (M : TypeInterpretation.{u, v, w} Base boolTy)

/-- Stage `C`-environment carrier `⟦Γ⟧_C = ⟦ρ₀⟧_{i₀} × … × ⟦ρ_{n-1}⟧_{i_{n-1}}`. -/
@[reducible]
def StageEnv : (Γ : Ctx Base) → CtxIdx M.baseIdx Γ → Type w
  | .nil, _ => PUnit.{w + 1}
  | .snoc Γ ρ, C => StageEnv Γ C.1 × (M.sys ρ).carrier C.2

/-- Stage carrier equality across equal types and heterogeneously equal stage indices. -/
theorem TypeInterpretation.sys_carrier_eq_of_heq {ρ₁ ρ₂ : Ty Base} (hρ : ρ₁ = ρ₂)
    {i₁ : TyIdx M.baseIdx ρ₁} {i₂ : TyIdx M.baseIdx ρ₂} (hi : i₁ ≍ i₂) :
    (M.sys ρ₁).carrier i₁ = (M.sys ρ₂).carrier i₂ := by
  subst hρ; cases hi; rfl

private theorem sysConsistent_of_heq {ρ₁ ρ₂ : Ty Base} (hρ : ρ₁ = ρ₂)
    {i₁ : TyIdx M.baseIdx ρ₁} {i₂ : TyIdx M.baseIdx ρ₂} (hi : i₁ ≍ i₂)
    {x₁ : (M.sys ρ₁).carrier i₁} {x₂ : (M.sys ρ₂).carrier i₂} (hx : x₁ ≍ x₂)
    {y₁ : (M.sys ρ₁).carrier i₁} {y₂ : (M.sys ρ₂).carrier i₂} (hy : y₁ ≍ y₂)
    (h : (M.sys ρ₂).Consistent x₂ y₂) :
    (M.sys ρ₁).Consistent x₁ y₁ := by
  subst hρ; cases hi; cases hx; cases hy; exact h

/-- Variable lookup `a_k : (M.sys (Γ.getAt k hk)).carrier (C.getAt k hk)` in `StageEnv M Γ C`. -/
def StageEnv.getAt :
    {Γ : Ctx Base} → {C : CtxIdx M.baseIdx Γ} → StageEnv M Γ C →
      (k : ℕ) → (hk : k < Γ.length) → (M.sys (Γ.getAt k hk)).carrier (C.getAt k hk)
  | .nil, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | .snoc Γ ρ, C, a, k, hk =>
    if hlt : k < Γ.length then
      cast
        (M.sys_carrier_eq_of_heq (Ctx.getAt_snoc_lt Γ ρ hlt hk).symm
          (CtxIdx.getAt_snoc_lt_heq Γ ρ C hlt hk).symm)
        (StageEnv.getAt a.1 k hlt)
    else
      have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
      cast
        (M.sys_carrier_eq_of_heq
          (by subst heq; exact (Ctx.getAt_snoc_eq Γ ρ hk).symm)
          (by subst heq; exact (CtxIdx.getAt_snoc_eq_heq Γ ρ C hk).symm))
        a.2

theorem StageEnv.getAt_snoc_eq_heq {Γ : Ctx Base} {ρ : Ty Base} {C : CtxIdx M.baseIdx (Γ.snoc ρ)}
    (a : StageEnv M (Γ.snoc ρ) C) (hk : Γ.length < (Γ.snoc ρ).length) :
    StageEnv.getAt M a Γ.length hk ≍ a.2 := by
  dsimp only [StageEnv.getAt]
  rw [dite_eq_right (Nat.lt_irrefl Γ.length)]
  exact cast_heq _ a.2

theorem StageEnv.getAt_snoc_lt_heq {Γ : Ctx Base} {ρ : Ty Base} {C : CtxIdx M.baseIdx (Γ.snoc ρ)}
    (a : StageEnv M (Γ.snoc ρ) C) {k : ℕ} (hlt : k < Γ.length) (hk : k < (Γ.snoc ρ).length) :
    StageEnv.getAt M a k hk ≍ StageEnv.getAt M a.1 k hlt := by
  dsimp only [StageEnv.getAt]
  rw [dite_eq_left hlt]
  exact cast_heq _ _

/-- Coordinate-wise stage consistency `a ≍ a'` between two `C`-environments. -/
def StageEnvConsistent :
    {Γ : Ctx Base} → {C : CtxIdx M.baseIdx Γ} → StageEnv M Γ C → StageEnv M Γ C → Prop
  | .nil, _, _, _ => True
  | .snoc _ ρ, _, a, a' => StageEnvConsistent a.1 a'.1 ∧ (M.sys ρ).Consistent a.2 a'.2

/-- `StageEnvConsistent` is reflexive on every `C`-environment. -/
theorem StageEnvConsistent.refl :
    {Γ : Ctx Base} → {C : CtxIdx M.baseIdx Γ} → (a : StageEnv M Γ C) → StageEnvConsistent M a a
  | .nil, _, _ => trivial
  | .snoc _ ρ, _, a => ⟨StageEnvConsistent.refl a.1, (M.sys ρ).consistent_refl a.2⟩

/-- Coordinate lookup preserves `StageEnvConsistent`. -/
theorem StageEnvConsistent.getAt {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ}
    {a a' : StageEnv M Γ C} (h : StageEnvConsistent M a a') (k : ℕ) (hk : k < Γ.length) :
    (M.sys (Γ.getAt k hk)).Consistent (StageEnv.getAt M a k hk) (StageEnv.getAt M a' k hk) := by
  induction Γ with
  | nil => exact absurd hk (Nat.not_lt_zero _)
  | snoc Γ ρ ih =>
    by_cases hlt : k < Γ.length
    · exact sysConsistent_of_heq M (Ctx.getAt_snoc_lt Γ ρ hlt hk)
        (CtxIdx.getAt_snoc_lt_heq Γ ρ C hlt hk) (StageEnv.getAt_snoc_lt_heq M a hlt hk)
        (StageEnv.getAt_snoc_lt_heq M a' hlt hk) (ih h.1 hlt)
    · have heq : k = Γ.length := Nat.le_antisymm (Nat.lt_succ_iff.mp hk) (Nat.not_lt.mp hlt)
      subst heq
      exact sysConsistent_of_heq M (Ctx.getAt_snoc_eq Γ ρ hk) (CtxIdx.getAt_snoc_eq_heq Γ ρ C hk)
        (StageEnv.getAt_snoc_eq_heq M a hk) (StageEnv.getAt_snoc_eq_heq M a' hk) h.2

/-- Stage evaluation paired with proof of `StageEnvConsistent` preservation. -/
def evalStateWithConsistent :
    {Γ : Ctx Base} → {C : CtxIdx M.baseIdx Γ} → {r : Term Base} → {ρ : Ty Base} →
      {d_ty : HasType Γ r ρ} → {j : TyIdx M.baseIdx ρ} →
      HasState boolTy M.baseIdx C r ρ d_ty j →
      {f : StageEnv M Γ C → (M.sys ρ).carrier j //
        ∀ {a a' : StageEnv M Γ C}, StageEnvConsistent M a a' →
          (M.sys ρ).Consistent (f a) (f a')}
  | _, _, _, _, _, _, .var_pos hk _ hle =>
    ⟨fun a ↦ (M.sys _).emb.emb hle (StageEnv.getAt M a _ hk),
     fun ha ↦ (M.sys _).emb.map_consistent hle (ha.getAt M _ hk)⟩
  | _, _, _, _, _, _, .var_neg hk _ hle =>
    ⟨fun a ↦ (M.sys _).proj.proj hle (StageEnv.getAt M a _ hk),
     fun ha ↦ (M.sys _).proj.map_consistent hle (ha.getAt M _ hk)⟩
  | _, _, _, _, _, _, .app (ρ := ρ) (σ := σ) d_r d_s =>
    let fr := evalStateWithConsistent d_r
    let fs := evalStateWithConsistent d_s
    ⟨fun a ↦ fr.1 a (fs.1 a),
     fun ha ↦ by
       have hfr := ((M.sys (.arr ρ σ)).consistent_self_iff_pmap _ _).mp (fr.2 ha)
       have hfs := ((M.sys ρ).consistent_self_iff_pmap _ _).mp (fs.2 ha)
       exact (M.sys σ).consistent_of_pmap (hfr _ _ hfs)⟩
  | _, _, _, _, _, _, .lam (ρ := ρ) (σ := σ) d_body =>
    let fb := evalStateWithConsistent d_body
    ⟨fun a ↦
      { toFun := fun b ↦ fb.1 (a, b)
        map_consistent := fun hb ↦ fb.2 ⟨StageEnvConsistent.refl M a, hb⟩ },
     fun ha ↦
       ((M.sys (.arr ρ σ)).consistent_self_iff_pmap _ _).mpr fun _ _ hbb' ↦
         ((M.sys σ).consistent_self_iff_pmap _ _).mp
           (fb.2 ⟨ha, (M.sys ρ).consistent_of_pmap hbb'⟩)⟩

/-- Stage-indexed factor-system evaluation `⟦r⟧_{a : C}^j : (M.sys ρ).carrier j` of a state
judgement derivation `d_st : r :_C^j` relative to a `C`-environment `a : StageEnv M Γ C`. -/
def evalState {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base} {ρ : Ty Base}
    {d_ty : HasType Γ r ρ} {j : TyIdx M.baseIdx ρ}
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty j) (a : StageEnv M Γ C) :
    (M.sys ρ).carrier j :=
  (evalStateWithConsistent M d_st).1 a

/-- `evalState` preserves stage-environment consistency `StageEnvConsistent`. -/
theorem evalState_map_consistent {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {ρ : Ty Base} {d_ty : HasType Γ r ρ} {j : TyIdx M.baseIdx ρ}
    (d_st : HasState boolTy M.baseIdx C r ρ d_ty j)
    {a a' : StageEnv M Γ C} (ha : StageEnvConsistent M a a') :
    (M.sys ρ).Consistent (evalState M d_st a) (evalState M d_st a') :=
  (evalStateWithConsistent M d_st).2 ha

@[simp]
theorem evalState_var_pos {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {k : ℕ} (hk : k < Γ.length)
    {j : TyIdx M.baseIdx (Γ.getAt k hk)} (hpos : IsPos boolTy (Γ.getAt k hk))
    (hle : C.getAt k hk ≤ j) (a : StageEnv M Γ C) :
    evalState M (.var_pos hk hpos hle) a =
      (M.sys (Γ.getAt k hk)).emb.emb hle (StageEnv.getAt M a k hk) := rfl

@[simp]
theorem evalState_var_neg {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {k : ℕ} (hk : k < Γ.length)
    {j : TyIdx M.baseIdx (Γ.getAt k hk)} (hneg : IsNeg boolTy (Γ.getAt k hk))
    (hle : j ≤ C.getAt k hk) (a : StageEnv M Γ C) :
    evalState M (.var_neg hk hneg hle) a =
      (M.sys (Γ.getAt k hk)).proj.proj hle (StageEnv.getAt M a k hk) := rfl

@[simp]
theorem evalState_app {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r s : Term Base} {ρ σ : Ty Base}
    {d₁ : HasType Γ r (.arr ρ σ)} {d₂ : HasType Γ s ρ}
    {i : TyIdx M.baseIdx ρ} {j : TyIdx M.baseIdx σ}
    (d_r : HasState boolTy M.baseIdx C r (.arr ρ σ) d₁ (.arr i j))
    (d_s : HasState boolTy M.baseIdx C s ρ d₂ i) (a : StageEnv M Γ C) :
    evalState M (.app d_r d_s) a = evalState M d_r a (evalState M d_s a) := rfl

@[simp]
theorem evalState_lam_apply {Γ : Ctx Base} {C : CtxIdx M.baseIdx Γ} {r : Term Base}
    {ρ σ : Ty Base} {d : HasType (Γ.snoc ρ) r σ}
    {i : TyIdx M.baseIdx ρ} {j : TyIdx M.baseIdx σ}
    (d_body : HasState boolTy M.baseIdx (.snoc C i) r σ d j)
    (a : StageEnv M Γ C) (b : (M.sys ρ).carrier i) :
    evalState M (.lam d_body) a b = evalState M d_body (a, b) := rfl

end StageEvaluation

end Papers.arxiv_2407_00220
