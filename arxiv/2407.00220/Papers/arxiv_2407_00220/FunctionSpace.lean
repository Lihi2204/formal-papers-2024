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

public import Mathlib.Order.Directed
public import Papers.arxiv_2407_00220.FactorSystem

/-!
# Function Space of Factor Systems

This module formalizes the function space construction `[M_I → N_J]` on the product index preorder
`I × J` and its structural preservation properties from Section 2.2 of
Matthias Eberl, *A Reflection Principle for Potential Infinite Models of Type Theory*
(`arXiv:2407.00220v1`).

## Main declarations

- `funSpaceIndex_nonempty` and `funSpaceIndex_isDirected`: nonemptiness and directedness of the
  product index preorder `I × J`.
- `ConsistentFun`: consistency-preserving functions `f : M.carrier i → N.carrier j` at stage
  `(i, j) : I × J`, forming the stage carriers `[M_i → N_j]`.
- `funSpaceSystem`, `funSpacePrefactorSystem`, `funSpaceCompEmb`, `funSpaceCompProj`, and
  `funSpaceFactorSystem`: the logical-relation predecessor order and embedding-projection pair
  equipping `[M_I → N_J]` with the structure of a factor system over `I × J`.
- `funSpace_isStandard`, `funSpace_isStable`, `funSpace_isDirect`, `funSpace_isInverse`, and
  `funspprop` (Proposition `\label{funspprop}`): preservation of standardness `(Fun)` and
  stability `(Stab)` from `N`, and contravariant-covariant duality between direct and inverse
  factor systems.

## Source correspondence

- Section 2.2: `ConsistentFun`, `funSpaceSystem`,
  `funSpacePrefactorSystem`, `funSpaceCompEmb`, `funSpaceCompProj`, `funSpaceFactorSystem`.
- Proposition `\label{funspprop}`: `funSpace_isStandard`, `funSpace_isStable`,
  `funSpace_isDirect`, `funSpace_isInverse`, `funspprop`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

/-! ### Product Index Preorder -/

/-- Nonemptiness of the product index preorder `I × J` for the function space `[M_I → N_J]`. -/
theorem funSpaceIndex_nonempty (I J : Type*) [Nonempty I] [Nonempty J] : Nonempty (I × J) :=
  inferInstance

/-- Directedness of the product index preorder `I × J` when `I` and `J` are directed. -/
theorem funSpaceIndex_isDirected (I J : Type*) [Preorder I] [IsDirected I (· ≤ ·)]
    [Preorder J] [IsDirected J (· ≤ ·)] : IsDirected (I × J) (· ≤ ·) where
  directed a b := by
    obtain ⟨c₁, ha₁, hb₁⟩ := directed_of (· ≤ ·) a.1 b.1
    obtain ⟨c₂, ha₂, hb₂⟩ := directed_of (· ≤ ·) a.2 b.2
    exact ⟨(c₁, c₂), ⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩

/-! ### Consistency-Preserving Stage Functions (`[M_i → N_j]`) -/

/-- A consistency-preserving function `f : M.carrier i → N.carrier j` between stages `i : I`
and `j : J`, representing an element of `[M_i → N_j]` in Section 2.2. -/
@[ext]
structure ConsistentFun {I J : Type*} [Preorder I] [Preorder J]
    (M : System I) (N : System J) (i : I) (j : J) where
  /-- The underlying total function between stage carriers. -/
  toFun : M.carrier i → N.carrier j
  /-- Preservation of stage consistency `≍`. -/
  map_consistent : ∀ {a b : M.carrier i}, M.Consistent a b → N.Consistent (toFun a) (toFun b)

namespace ConsistentFun

variable {I J : Type*} [Preorder I] [Preorder J] {M : System I} {N : System J} {i : I} {j : J}

/-- Coerce a `ConsistentFun` to its underlying stage function. -/
instance instCoeFun : CoeFun (ConsistentFun M N i j) (fun _ ↦ M.carrier i → N.carrier j) where
  coe := toFun

@[simp]
theorem coe_mk (f : M.carrier i → N.carrier j)
    (hf : ∀ {a b : M.carrier i}, M.Consistent a b → N.Consistent (f a) (f b)) :
    ((⟨f, hf⟩ : ConsistentFun M N i j) : M.carrier i → N.carrier j) = f :=
  rfl

theorem mk_apply (f : M.carrier i → N.carrier j)
    (hf : ∀ {a b : M.carrier i}, M.Consistent a b → N.Consistent (f a) (f b))
    (a : M.carrier i) :
    (⟨f, hf⟩ : ConsistentFun M N i j) a = f a :=
  rfl

/-- When `M` is standard, consistency at stage `i` is equality, so every total function
`M.carrier i → N.carrier j` preserves consistency. -/
@[simp]
theorem consistent_fun_iff_forall_of_isStandard (hM : M.IsStandard)
    (f : M.carrier i → N.carrier j) :
    (∀ a b : M.carrier i, M.Consistent a b → N.Consistent (f a) (f b)) ↔ True :=
  iff_true_intro fun a _ hab ↦ (hM.consistent_iff_eq.mp hab) ▸ N.consistent_refl (f a)

/-- Construct a `ConsistentFun` from any total function when the domain system `M` is standard. -/
def ofIsStandard (hM : M.IsStandard) (f : M.carrier i → N.carrier j) :
    ConsistentFun M N i j where
  toFun := f
  map_consistent hab := (hM.consistent_iff_eq.mp hab) ▸ N.consistent_refl (f _)

/-- When the domain system `M` is standard (`(Fun)`), `[M_i → N_j]` is canonically equivalent to
the full function space `M.carrier i → N.carrier j` (Section 2.2). -/
def equivFunOfIsStandard (hM : M.IsStandard) :
    ConsistentFun M N i j ≃ (M.carrier i → N.carrier j) where
  toFun := toFun
  invFun := ofIsStandard hM
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivFunOfIsStandard_apply (hM : M.IsStandard) (f : ConsistentFun M N i j) :
    equivFunOfIsStandard hM f = f.toFun :=
  rfl

@[simp]
theorem equivFunOfIsStandard_symm_apply (hM : M.IsStandard) (f : M.carrier i → N.carrier j) :
    (equivFunOfIsStandard hM).symm f = ofIsStandard hM f :=
  rfl

end ConsistentFun

/-! ### Function Space System, Embeddings, Projections, and Factor System -/

/-- The underlying `System (I × J)` of the function space `[M_I → N_J]`, equipped with the
logical-relation predecessor order `f' ↦ f ↔ ∀ a' a, M.pmap h.1 a' a → N.pmap h.2 (f' a') (f a)`. -/
@[reducible]
def funSpaceSystem {I J : Type*} [Preorder I] [Preorder J]
    (M : System I) (N : PrefactorSystem J) : System (I × J) where
  carrier p := ConsistentFun M N.toSystem p.1 p.2
  pmap h f' f := ∀ a' a, M.pmap h.1 a' a → N.pmap h.2 (f' a') (f a)
  pmap_refl _ f a' a ha :=
    (N.consistent_self_iff_pmap (f a') (f a)).mp (f.map_consistent (M.consistent_of_pmap ha))

/-- Stage-carrier characterization for `funSpaceSystem`. -/
theorem funSpaceSystem_carrier {I J : Type*} [Preorder I] [Preorder J]
    (M : System I) (N : PrefactorSystem J) (p : I × J) :
    (funSpaceSystem M N).carrier p = ConsistentFun M N.toSystem p.1 p.2 :=
  rfl

/-- Logical-relation characterization of `pmap` in `funSpaceSystem`. -/
theorem funSpaceSystem_pmap_iff {I J : Type*} [Preorder I] [Preorder J]
    (M : System I) (N : PrefactorSystem J) {p' p : I × J} (h : p ≤ p')
    (f' : ConsistentFun M N.toSystem p'.1 p'.2) (f : ConsistentFun M N.toSystem p.1 p.2) :
    (funSpaceSystem M N).pmap h f' f ↔ ∀ a' a, M.pmap h.1 a' a → N.pmap h.2 (f' a') (f a) :=
  Iff.rfl

/-- The function space of a prefactor system with embeddings `M` and a prefactor system `N`
satisfies `(Factor)` (`\ref{pmapeq}`) and hence forms a `PrefactorSystem (I × J)`. -/
@[reducible]
def funSpacePrefactorSystem {I J : Type*} [Preorder I] [Preorder J]
    (M : PrefactorWithEmb I) (N : PrefactorSystem J) : PrefactorSystem (I × J) where
  toSystem := funSpaceSystem M.toSystem N
  consistent_iff_pmap h f' f := by
    refine ⟨fun hc a' a ha ↦ ?_, fun hp ↦ (funSpaceSystem M.toSystem N).consistent_of_pmap hp⟩
    obtain ⟨p'', h₁, h₂, f'', hp₁, hp₂⟩ := hc
    let a'' := M.emb.emb h₁.1 a'
    have ha''a' : M.pmap h₁.1 a'' a' := IsCoherentEmb.pmap_emb_self M.coherent_emb h₁.1 a'
    have ha''a : M.pmap h₂.1 a'' a := M.coherent_emb h.1 h₁.1 a' a ha
    have hcN : N.Consistent (f' a') (f a) :=
      ⟨p''.2, h₁.2, h₂.2, f'' a'', hp₁ a'' a' ha''a', hp₂ a'' a ha''a⟩
    exact (N.consistent_iff_pmap h.2 (f' a') (f a)).mp hcN

/-- Contravariant-covariant `≍`-embeddings `f ↦ N.emb ∘ f ∘ M.proj` on `funSpaceSystem`. -/
@[reducible]
def funSpaceCompEmb {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) :
    CompEmb (funSpaceSystem M.toSystem N.toPrefactorSystem) where
  emb h f :=
    { toFun := fun a' ↦ N.emb.emb h.2 (f (M.proj.proj h.1 a'))
      map_consistent := fun hab' ↦
        N.emb.map_consistent h.2 (f.map_consistent (M.proj.map_consistent h.1 hab')) }
  map_consistent {p p'} h {f g} hfg := by
    have hfg' : (funSpaceSystem M.toSystem N.toPrefactorSystem).pmap (le_refl _) f g :=
      ((funSpacePrefactorSystem M.toPrefactorWithEmb N.toPrefactorSystem).consistent_self_iff_pmap
        f g).mp hfg
    refine ((funSpacePrefactorSystem M.toPrefactorWithEmb
      N.toPrefactorSystem).consistent_self_iff_pmap _ _).mpr fun a' b' hab' ↦ ?_
    have hpM : M.pmap (le_refl _) (M.proj.proj h.1 a') (M.proj.proj h.1 b') :=
      (M.consistent_self_iff_pmap _ _).mp
        (M.proj.map_consistent h.1 (M.consistent_of_pmap hab'))
    have hcN : N.Consistent (N.emb.emb h.2 (f (M.proj.proj h.1 a')))
        (N.emb.emb h.2 (g (M.proj.proj h.1 b'))) :=
      N.emb.map_consistent h.2 (N.consistent_of_pmap (hfg' _ _ hpM))
    exact (N.consistent_self_iff_pmap _ _).mp hcN
  emb_refl p f := by
    refine ((funSpacePrefactorSystem M.toPrefactorWithEmb
      N.toPrefactorSystem).consistent_self_iff_pmap _ _).mpr fun a' a ha ↦ ?_
    have hcM : M.Consistent (M.proj.proj (le_refl p.1) a') a :=
      M.consistent_trans_self (M.proj.proj_refl p.1 a') (M.consistent_of_pmap ha)
    have hcN : N.Consistent (N.emb.emb (le_refl p.2) (f (M.proj.proj (le_refl p.1) a'))) (f a) :=
      N.consistent_trans_self (N.emb.emb_refl p.2 _) (f.map_consistent hcM)
    exact (N.consistent_self_iff_pmap _ _).mp hcN
  emb_trans {p p' p''} h₁ h₂ f := by
    refine ((funSpacePrefactorSystem M.toPrefactorWithEmb
      N.toPrefactorSystem).consistent_self_iff_pmap _ _).mpr fun a'' b'' hab'' ↦ ?_
    have hcM : M.Consistent (M.proj.proj h₁.1 (M.proj.proj h₂.1 a''))
        (M.proj.proj (le_trans h₁.1 h₂.1) b'') :=
      M.consistent_trans_self (M.proj.proj_trans h₁.1 h₂.1 a'')
        (M.proj.map_consistent (le_trans h₁.1 h₂.1) (M.consistent_of_pmap hab''))
    have hcN₁ : N.Consistent
        (N.emb.emb h₂.2 (N.emb.emb h₁.2 (f (M.proj.proj h₁.1 (M.proj.proj h₂.1 a'')))))
        (N.emb.emb (le_trans h₁.2 h₂.2) (f (M.proj.proj h₁.1 (M.proj.proj h₂.1 a'')))) :=
      N.emb.emb_trans h₁.2 h₂.2 _
    have hcN₂ : N.Consistent
        (N.emb.emb (le_trans h₁.2 h₂.2) (f (M.proj.proj h₁.1 (M.proj.proj h₂.1 a''))))
        (N.emb.emb (le_trans h₁.2 h₂.2) (f (M.proj.proj (le_trans h₁.1 h₂.1) b''))) :=
      N.emb.map_consistent (le_trans h₁.2 h₂.2) (f.map_consistent hcM)
    exact (N.consistent_self_iff_pmap _ _).mp (N.consistent_trans_self hcN₁ hcN₂)

/-- Contravariant-covariant `≍`-projections `f' ↦ N.proj ∘ f' ∘ M.emb` on `funSpaceSystem`. -/
@[reducible]
def funSpaceCompProj {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) :
    CompProj (funSpaceSystem M.toSystem N.toPrefactorSystem) where
  proj h f' :=
    { toFun := fun a ↦ N.proj.proj h.2 (f' (M.emb.emb h.1 a))
      map_consistent := fun hab ↦
        N.proj.map_consistent h.2 (f'.map_consistent (M.emb.map_consistent h.1 hab)) }
  map_consistent {p p'} h {f' g'} hfg := by
    have hfg' : (funSpaceSystem M.toSystem N.toPrefactorSystem).pmap (le_refl _) f' g' :=
      ((funSpacePrefactorSystem M.toPrefactorWithEmb N.toPrefactorSystem).consistent_self_iff_pmap
        f' g').mp hfg
    refine ((funSpacePrefactorSystem M.toPrefactorWithEmb
      N.toPrefactorSystem).consistent_self_iff_pmap _ _).mpr fun a b hab ↦ ?_
    have hpM : M.pmap (le_refl _) (M.emb.emb h.1 a) (M.emb.emb h.1 b) :=
      (M.consistent_self_iff_pmap _ _).mp
        (M.emb.map_consistent h.1 (M.consistent_of_pmap hab))
    have hcN : N.Consistent (N.proj.proj h.2 (f' (M.emb.emb h.1 a)))
        (N.proj.proj h.2 (g' (M.emb.emb h.1 b))) :=
      N.proj.map_consistent h.2 (N.consistent_of_pmap (hfg' _ _ hpM))
    exact (N.consistent_self_iff_pmap _ _).mp hcN
  proj_refl p f' := by
    refine ((funSpacePrefactorSystem M.toPrefactorWithEmb
      N.toPrefactorSystem).consistent_self_iff_pmap _ _).mpr fun a' a ha ↦ ?_
    have hcM : M.Consistent (M.emb.emb (le_refl p.1) a') a :=
      M.consistent_trans_self (M.emb.emb_refl p.1 a') (M.consistent_of_pmap ha)
    have hcN : N.Consistent (N.proj.proj (le_refl p.2) (f' (M.emb.emb (le_refl p.1) a'))) (f' a) :=
      N.consistent_trans_self (N.proj.proj_refl p.2 _) (f'.map_consistent hcM)
    exact (N.consistent_self_iff_pmap _ _).mp hcN
  proj_trans {p p' p''} h₁ h₂ f'' := by
    refine ((funSpacePrefactorSystem M.toPrefactorWithEmb
      N.toPrefactorSystem).consistent_self_iff_pmap _ _).mpr fun a b hab ↦ ?_
    have hcM : M.Consistent (M.emb.emb h₂.1 (M.emb.emb h₁.1 a))
        (M.emb.emb (le_trans h₁.1 h₂.1) b) :=
      M.consistent_trans_self (M.emb.emb_trans h₁.1 h₂.1 a)
        (M.emb.map_consistent (le_trans h₁.1 h₂.1) (M.consistent_of_pmap hab))
    have hcN₁ : N.Consistent
        (N.proj.proj h₁.2 (N.proj.proj h₂.2 (f'' (M.emb.emb h₂.1 (M.emb.emb h₁.1 a)))))
        (N.proj.proj (le_trans h₁.2 h₂.2) (f'' (M.emb.emb h₂.1 (M.emb.emb h₁.1 a)))) :=
      N.proj.proj_trans h₁.2 h₂.2 _
    have hcN₂ : N.Consistent
        (N.proj.proj (le_trans h₁.2 h₂.2) (f'' (M.emb.emb h₂.1 (M.emb.emb h₁.1 a))))
        (N.proj.proj (le_trans h₁.2 h₂.2) (f'' (M.emb.emb (le_trans h₁.1 h₂.1) b))) :=
      N.proj.map_consistent (le_trans h₁.2 h₂.2) (f''.map_consistent hcM)
    exact (N.consistent_self_iff_pmap _ _).mp (N.consistent_trans_self hcN₁ hcN₂)

/-- Coherence `(Emb)` (`\ref{embcond}`) for `funSpaceCompEmb`. -/
theorem funSpaceCompEmb_isCoherentEmb {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) :
    IsCoherentEmb (funSpaceCompEmb M N) := by
  intro p p' p'' h₁ h₂ f' f hp a'' a ha
  exact N.coherent_emb h₁.2 h₂.2 _ _ (hp _ _ (M.coherent_proj h₁.1 h₂.1 a'' a ha))

/-- Coherence `(Proj)` (`\ref{projcond}`) for `funSpaceCompProj`. -/
theorem funSpaceCompProj_isCoherentProj {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) :
    IsCoherentProj (funSpaceCompProj M N) := by
  intro p p' p'' h₁ h₂ f'' f hp a' a ha
  exact N.coherent_proj h₁.2 h₂.2 _ _ (hp _ _ (M.coherent_emb h₁.1 h₂.1 a' a ha))

/-- The embedding-projection pair property `proj h (emb h f) ≍ f` for the function space. -/
theorem funSpace_emb_proj_pair {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) :
    CompEmbProjPair (funSpaceCompEmb M N) (funSpaceCompProj M N) := by
  intro p p' h f
  refine ((funSpacePrefactorSystem M.toPrefactorWithEmb
    N.toPrefactorSystem).consistent_self_iff_pmap _ _).mpr fun a b hab ↦ ?_
  have hcM : M.Consistent (M.proj.proj h.1 (M.emb.emb h.1 a)) b :=
    M.consistent_trans_self (M.emb_proj_pair h.1 a) (M.consistent_of_pmap hab)
  have hcN₁ : N.Consistent
      (N.proj.proj h.2 (N.emb.emb h.2 (f (M.proj.proj h.1 (M.emb.emb h.1 a)))))
      (f (M.proj.proj h.1 (M.emb.emb h.1 a))) :=
    N.emb_proj_pair h.2 _
  have hcN₂ : N.Consistent (f (M.proj.proj h.1 (M.emb.emb h.1 a))) (f b) :=
    f.map_consistent hcM
  exact (N.consistent_self_iff_pmap _ _).mp (N.consistent_trans_self hcN₁ hcN₂)

/-- The function space factor system `[M_I → N_J]` over `I × J` for two factor systems `M`
and `N` (Section 2.2). -/
@[reducible]
def funSpaceFactorSystem {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) : FactorSystem (I × J) where
  toPrefactorSystem := funSpacePrefactorSystem M.toPrefactorWithEmb N.toPrefactorSystem
  emb := funSpaceCompEmb M N
  proj := funSpaceCompProj M N
  coherent_emb := funSpaceCompEmb_isCoherentEmb M N
  coherent_proj := funSpaceCompProj_isCoherentProj M N
  emb_proj_pair := funSpace_emb_proj_pair M N

/-- Underlying system identification for `funSpaceFactorSystem`. -/
theorem funSpaceFactorSystem_toSystem {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) :
    (funSpaceFactorSystem M N).toSystem = funSpaceSystem M.toSystem N.toPrefactorSystem :=
  rfl

/-- Logical-relation characterization of `pmap` in `funSpaceFactorSystem`. -/
theorem funSpaceFactorSystem_pmap_iff {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) {p' p : I × J} (h : p ≤ p')
    (f' : (funSpaceFactorSystem M N).carrier p') (f : (funSpaceFactorSystem M N).carrier p) :
    (funSpaceFactorSystem M N).pmap h f' f ↔
      ∀ a' a, M.pmap h.1 a' a → N.pmap h.2 (f' a') (f a) :=
  Iff.rfl

/-- Pointwise evaluation of embeddings in `funSpaceFactorSystem`. -/
theorem funSpaceFactorSystem_emb_apply {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) {p p' : I × J} (h : p ≤ p')
    (f : (funSpaceFactorSystem M N).carrier p) (a' : M.carrier p'.1) :
    ((funSpaceFactorSystem M N).emb.emb h f) a' = N.emb.emb h.2 (f (M.proj.proj h.1 a')) :=
  rfl

/-- Pointwise evaluation of projections in `funSpaceFactorSystem`. -/
theorem funSpaceFactorSystem_proj_apply {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) {p p' : I × J} (h : p ≤ p')
    (f' : (funSpaceFactorSystem M N).carrier p') (a : M.carrier p.1) :
    ((funSpaceFactorSystem M N).proj.proj h f') a = N.proj.proj h.2 (f' (M.emb.emb h.1 a)) :=
  rfl

/-! ### Preservation and Duality Properties (`\ref{funspprop}`) -/

/-- Proposition `\label{funspprop}` (1a): If the codomain factor system `N` is standard
(`(Fun)`), then so is the function space factor system `[M_I → N_J]`. -/
theorem funSpace_isStandard {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) (hN : N.IsStandard) :
    (funSpaceFactorSystem M N).IsStandard := by
  let S := funSpaceFactorSystem M N
  intro p f g
  refine ⟨PrefactorSystem.consistent_self_iff_pmap S.toPrefactorSystem f g,
    ⟨fun hp ↦ ?_, fun heq ↦ heq ▸ S.pmap_refl p f⟩⟩
  ext a
  exact (hN p.2 (f a) (g a)).2.mp (hp a a (M.pmap_refl p.1 a))

/-- Proposition `\label{funspprop}` (1b): If the codomain factor system `N` is stable
(`(Stab)`), then so is the function space factor system `[M_I → N_J]`. -/
theorem funSpace_isStable {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) (hN : N.IsStable) :
    (funSpaceFactorSystem M N).IsStable := by
  let S := funSpaceFactorSystem M N
  intro p' p h f' f g hp hfg a' a ha
  have hfg_pmap : N.pmap (le_refl p.2) (f a) (g a) :=
    ((PrefactorSystem.consistent_self_iff_pmap S.toPrefactorSystem f g).mp hfg) a a
      (M.pmap_refl p.1 a)
  exact hN h.2 (f' a') (f a) (g a) (hp a' a ha) (N.consistent_of_pmap hfg_pmap)

/-- Proposition `\label{funspprop}` (2): If `M` is an inverse factor system and `N` is a
direct factor system, then the function space factor system `[M_I → N_J]` is direct. -/
theorem funSpace_isDirect {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J)
    (hMinv : IsInverse M.toPrefactorWithProj) (hNdir : IsDirect N.toPrefactorWithEmb) :
    IsDirect (funSpaceFactorSystem M N).toPrefactorWithEmb := by
  intro p p' h (f' : ConsistentFun M.toSystem N.toSystem p'.1 p'.2)
    (f : ConsistentFun M.toSystem N.toSystem p.1 p.2)
  refine ⟨fun hp ↦ ((funSpaceFactorSystem M N).toPrefactorWithEmb.consistent_self_iff_pmap
      _ _).mpr fun a' b' hab' ↦ ?_,
    fun hc a' a ha ↦ ?_⟩
  · have hcM : M.Consistent (M.proj.proj h.1 a') (M.proj.proj h.1 b') :=
      M.proj.map_consistent h.1 (M.consistent_of_pmap hab')
    have hpM : M.pmap h.1 a' (M.proj.proj h.1 b') :=
      (hMinv h.1 a' (M.proj.proj h.1 b')).mpr hcM
    have hcN : N.Consistent (f' a') (N.emb.emb h.2 (f (M.proj.proj h.1 b'))) :=
      (hNdir h.2 (f' a') (f (M.proj.proj h.1 b'))).mp (hp _ _ hpM)
    exact (N.consistent_self_iff_pmap _ _).mp hcN
  · have hp' := ((funSpaceFactorSystem M N).toPrefactorWithEmb.consistent_self_iff_pmap
      _ _).mp hc
    have hcM : M.Consistent (M.proj.proj h.1 a') a := (hMinv h.1 a' a).mp ha
    have hcN₁ : N.Consistent (f' a') (N.emb.emb h.2 (f (M.proj.proj h.1 a'))) :=
      N.consistent_of_pmap (hp' a' a' (M.pmap_refl p'.1 a'))
    have hcN₂ : N.Consistent (N.emb.emb h.2 (f (M.proj.proj h.1 a'))) (N.emb.emb h.2 (f a)) :=
      N.emb.map_consistent h.2 (f.map_consistent hcM)
    exact (hNdir h.2 (f' a') (f a)).mpr (N.consistent_trans_self hcN₁ hcN₂)

/-- Proposition `\label{funspprop}` (3): If `M` is a direct factor system and `N` is an
inverse factor system, then the function space factor system `[M_I → N_J]` is inverse. -/
theorem funSpace_isInverse {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J)
    (hMdir : IsDirect M.toPrefactorWithEmb) (hNinv : IsInverse N.toPrefactorWithProj) :
    IsInverse (funSpaceFactorSystem M N).toPrefactorWithProj := by
  intro p p' h (f' : ConsistentFun M.toSystem N.toSystem p'.1 p'.2)
    (f : ConsistentFun M.toSystem N.toSystem p.1 p.2)
  refine ⟨fun hp ↦ ((funSpaceFactorSystem M N).toPrefactorWithProj.consistent_self_iff_pmap
      _ _).mpr fun a b hab ↦ ?_,
    fun hc a' a ha ↦ ?_⟩
  · have hcM : M.Consistent (M.emb.emb h.1 a) (M.emb.emb h.1 b) :=
      M.emb.map_consistent h.1 (M.consistent_of_pmap hab)
    have hpM : M.pmap h.1 (M.emb.emb h.1 a) b :=
      (hMdir h.1 (M.emb.emb h.1 a) b).mpr hcM
    have hcN : N.Consistent (N.proj.proj h.2 (f' (M.emb.emb h.1 a))) (f b) :=
      (hNinv h.2 (f' (M.emb.emb h.1 a)) (f b)).mp (hp _ _ hpM)
    exact (N.consistent_self_iff_pmap _ _).mp hcN
  · have hp' := ((funSpaceFactorSystem M N).toPrefactorWithProj.consistent_self_iff_pmap
      _ _).mp hc
    have hcM : M.Consistent a' (M.emb.emb h.1 a) := (hMdir h.1 a' a).mp ha
    have hcN₁ : N.Consistent (N.proj.proj h.2 (f' a')) (N.proj.proj h.2 (f' (M.emb.emb h.1 a))) :=
      N.proj.map_consistent h.2 (f'.map_consistent hcM)
    have hcN₂ : N.Consistent (N.proj.proj h.2 (f' (M.emb.emb h.1 a))) (f a) :=
      N.consistent_of_pmap (hp' a a (M.pmap_refl p.1 a))
    exact (hNinv h.2 (f' a') (f a)).mpr (N.consistent_trans_self hcN₁ hcN₂)

/-- Proposition `\label{funspprop}`: The function space factor system `[M_I → N_J]` preserves
standardness `(Fun)` and stability `(Stab)` from `N`, is direct whenever `M` is inverse and `N` is
direct, and is inverse whenever `M` is direct and `N` is inverse. -/
theorem funspprop {I J : Type*} [Preorder I] [Preorder J]
    (M : FactorSystem I) (N : FactorSystem J) :
    (N.IsStandard → (funSpaceFactorSystem M N).IsStandard) ∧
    (N.IsStable → (funSpaceFactorSystem M N).IsStable) ∧
    (IsInverse M.toPrefactorWithProj → IsDirect N.toPrefactorWithEmb →
      IsDirect (funSpaceFactorSystem M N).toPrefactorWithEmb) ∧
    (IsDirect M.toPrefactorWithEmb → IsInverse N.toPrefactorWithProj →
      IsInverse (funSpaceFactorSystem M N).toPrefactorWithProj) :=
  ⟨funSpace_isStandard M N, funSpace_isStable M N,
   funSpace_isDirect M N, funSpace_isInverse M N⟩

end Papers.arxiv_2407_00220
