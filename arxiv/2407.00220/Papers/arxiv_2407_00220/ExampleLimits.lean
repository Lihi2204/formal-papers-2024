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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Papers.arxiv_2407_00220.Examples
public import Papers.arxiv_2407_00220.DynamicElements

/-!
# Concrete Factor Limits of Direct, Inverse, and Natural-Number Systems

This module formalizes Example `\label{dirinvex2}` from Section 2.3 of
Matthias Eberl, *A Reflection Principle for Potential Infinite Models of Type Theory*
(`arXiv:2407.00220v1`), directly on Mathlib's `DirectedSystem`, `DirectLimit`, `InverseSystem`,
and `ℕ+` (`PNat`), paired with `PrefactorTarget`, `FactorTarget`, `IsPrefactorLimit`,
`IsFactorLimit`, and `DynamicElement`.

## Main declarations

- `directLimSetoid`, `DirectLim`, `mathlibDirectLimitEquiv`, `directLimPmap`,
  `directLimPrefactorTarget`, `directLimFactorTarget`, `directLim_isPrefactorLimit`,
  `directLim_isFactorLimit`: direct limits of Mathlib `DirectedSystem`s (and equivalence with
  Mathlib's `FunLike`-bundled `DirectLimit`) as prefactor and factor limits of induced direct
  factor systems.
- `InverseLim`, `inverseLimPmap`, `inverseLimPrefactorTarget`, `inverseLimFactorTarget`,
  `inverseLim_isPrefactorLimit`, `inverseLim_isFactorLimit`: inverse limits of Mathlib
  `InverseSystem`s as prefactor and factor limits of induced inverse factor systems.
- `natTailFilter`, `natDirectFactorTarget`, `natDirect_isFactorLimit`, `natDirectLimEquiv`,
  `natInverseFactorTarget`, `natInverse_isFactorLimit`, `natInverseLimEquiv`,
  `natBothFactorTarget`, `natBoth_isFactorLimit`, `natBoth_not_equiv_directLim`,
  `natBoth_not_equiv_inverseLim`: concrete limits `ℕ`, `Option ℕ` (`ℕ_∞`), and `Unit` on `ℕ+`, and
  non-equivalence of `Unit` with the direct and inverse limits.

## Source correspondence

- Section 1.2: `natTailFilter`.
- Example `\label{dirinvex2}` (Section 2.3): `DirectLim`, `mathlibDirectLimitEquiv`,
  `directLimPrefactorTarget`, `directLimFactorTarget`, `directLim_isPrefactorLimit`,
  `directLim_isFactorLimit`, `directLim_equiv_dynamicElement`, `InverseLim`,
  `inverseLimPrefactorTarget`, `inverseLimFactorTarget`, `inverseLim_isPrefactorLimit`,
  `inverseLim_isFactorLimit`, `natDirectFactorTarget`, `natDirect_isFactorLimit`,
  `natDirectLimEquiv`, `natInverseFactorTarget`, `natInverse_isFactorLimit`,
  `natInverseLimEquiv`, `natBothFactorTarget`, `natBoth_isFactorLimit`,
  `natBoth_not_equiv_directLim`, `natBoth_not_equiv_inverseLim`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe u v w₂

private lemma isPrefactorLimit_of_equiv.{u₀, v₀, w₁, w₃, w₂'} {I : Type u₀} [Preorder I]
    {M : PrefactorSystem.{u₀, v₀} I} {D : PotentialFilter I}
    {L₁ : PrefactorTarget.{u₀, v₀, w₁} M D} {L₂ : PrefactorTarget.{u₀, v₀, w₃} M D}
    (h₁ : IsPrefactorLimit.{u₀, v₀, w₁, w₂'} L₁) (e : L₁.carrier ≃ L₂.carrier)
    (he : ∀ (x : L₁.carrier) (i : I) (a_i : M.carrier i),
      L₂.pmap (e x) i a_i ↔ L₁.pmap x i a_i) :
    IsPrefactorLimit.{u₀, v₀, w₃, w₂'} L₂ := fun N ↦ by
  obtain ⟨Φ₁, hΦ₁, hu₁⟩ := h₁ N
  refine ⟨fun x ↦ e (Φ₁ x), fun x i a_i hp ↦ (he (Φ₁ x) i a_i).mpr (hΦ₁ x i a_i hp), fun Ψ hΨ ↦ ?_⟩
  have hΨ' : (fun x ↦ e.symm (Ψ x)) = Φ₁ := hu₁ _ fun x i a_i hp ↦ by
    have h := (he (e.symm (Ψ x)) i a_i).mp
    rw [Equiv.apply_symm_apply] at h; exact h (hΨ x i a_i hp)
  funext x
  exact e.symm.injective (by simpa only [Equiv.symm_apply_apply] using congr_fun hΨ' x)

/-! ### General Direct Limits as Factor Limits -/

section DirectLimits

variable {I : Type u} [Preorder I] [IsDirectedOrder I] (F : I → Type v)
  (emb : ∀ ⦃i i' : I⦄, i ≤ i' → F i → F i') [_root_.DirectedSystem F emb]

/-- Equivalence relation on stage elements `(i, a_i)` of a Mathlib `DirectedSystem` under `≍`. -/
def directLimSetoid : Setoid (Σ i : I, F i) where
  r x y := (directToSystem F emb).Consistent x.2 y.2
  iseqv := { refl := fun x ↦ (directToSystem F emb).consistent_refl x.2
             symm := fun h ↦ (directToSystem F emb).consistent_symm h
             trans := fun hab hbc ↦ directSystem_consistent_trans F emb hab hbc }

/-- The direct limit (colimit) carrier `lim→(M_I)` of an unbundled `DirectedSystem F emb`. -/
def DirectLim : Type (max u v) := Quotient (directLimSetoid F emb)

/-- Canonical stage map sending `a : F i` to its equivalence class in `DirectLim F emb`. -/
def DirectLim.mk (i : I) (a : F i) : DirectLim F emb :=
  Quotient.mk (directLimSetoid F emb) ⟨i, a⟩

@[simp]
theorem DirectLim.mk_eq_mk_iff {i j : I} (a : F i) (b : F j) :
    DirectLim.mk F emb i a = DirectLim.mk F emb j b ↔
      (directToSystem F emb).Consistent a b :=
  Quotient.eq

/-- Top-to-stage predecessor relation on `DirectLim F emb`: `⟦⟨i, a⟩⟧ ↦ b_j` iff `a ≍ b_j`. -/
def directLimPmap : DirectLim F emb → ∀ j : I, F j → Prop :=
  Quotient.lift (fun x j b ↦ (directToSystem F emb).Consistent x.2 b) fun _ _ hxy ↦ by
    funext j b
    exact propext
      ⟨directSystem_consistent_trans F emb ((directToSystem F emb).consistent_symm hxy),
       directSystem_consistent_trans F emb hxy⟩

@[simp]
theorem directLimPmap_mk (i : I) (a : F i) (j : I) (b : F j) :
    directLimPmap F emb (DirectLim.mk F emb i a) j b ↔
      (directToSystem F emb).Consistent a b :=
  Iff.rfl

/-- `(DirectLim F emb, directLimPmap F emb)` as a `PrefactorTarget` for
`directToPrefactorSystem F emb`. -/
@[reducible]
def directLimPrefactorTarget (D : PotentialFilter I) :
    PrefactorTarget.{u, v, max u v} (directToPrefactorSystem F emb) D where
  carrier := DirectLim F emb
  pmap := directLimPmap F emb
  definedSet_mem q := Quotient.inductionOn q fun ⟨i, a⟩ ↦
    D.mem_of_superset (D.ici_mem i) fun j hj ↦
      ⟨emb hj a, (directSystem_consistent_iff F emb a (emb hj a)).mpr
        ⟨j, hj, le_refl j, (_root_.DirectedSystem.map_self (f := emb) _).symm⟩⟩
  pmap_of_pmap {q _ _} h {b' b} hqb' hqb :=
    Quotient.inductionOn q (fun ⟨_, _⟩ hqb' hqb ↦
      ((directToPrefactorSystem F emb).consistent_iff_pmap h b' b).mp
        (directSystem_consistent_trans F emb ((directToSystem F emb).consistent_symm hqb') hqb))
      hqb' hqb

/-- `DirectLim F emb` equipped with `DirectLim.mk F emb` and `projOfTarget` as a `FactorTarget` for
`directFactorSystemOfDirectedSystem F emb proj hpair`. -/
@[reducible]
noncomputable def directLimFactorTarget (proj : CompProj (directToSystem F emb))
    (hpair : CompEmbProjPair (directToCompEmb F emb) proj) (D : PotentialFilter I) :
    FactorTarget.{u, v, max u v} (directFactorSystemOfDirectedSystem F emb proj hpair) D :=
  let P := (directFactorSystemOfDirectedSystem F emb proj hpair).toPrefactorWithProj
  { toPrefactorTarget := directLimPrefactorTarget F emb D
    Emb := DirectLim.mk F emb
    Proj := projOfTarget (M := P) (directLimPrefactorTarget F emb D).toTarget
    Emb_consistent := fun {_ _ _} hab ↦ Quotient.sound hab
    Emb_emb := fun {_ _} h a ↦ Quotient.sound
      ((directToSystem F emb).consistent_of_pmap
        (IsCoherentEmb.pmap_emb_self (directSystem_isCoherentEmb F emb) h a))
    pmap_Emb := fun {_ _} _ {_ _} hp ↦ (directToSystem F emb).consistent_of_pmap hp
    Proj_proj := projOfTarget_proj (M := P) (directLimPrefactorTarget F emb D)
    pmap_Proj := pmap_projOfTarget (M := P) (directLimPrefactorTarget F emb D)
    Proj_Emb_pair := fun i a ↦ directSystem_consistent_trans F emb
      (projOfTarget_consistent (M := P) (directLimPrefactorTarget F emb D) (le_refl i)
        ((directToSystem F emb).consistent_refl a :
          (directLimPrefactorTarget F emb D).pmap (DirectLim.mk F emb i a) i a))
      (proj.proj_refl i a) }

/-- Over a nonempty directed preorder `I`, `directLimPrefactorTarget F emb D` is a prefactor limit
of `directToPrefactorSystem F emb` against prefactor targets in any universe `w₂`. -/
theorem directLim_isPrefactorLimit [Nonempty I] (D : PotentialFilter I) :
    IsPrefactorLimit.{u, v, max u v, w₂} (directLimPrefactorTarget F emb D) := fun N ↦ by
  classical
  have hex : ∀ x : N.carrier, ∃ p : Σ i : I, F i, N.pmap x p.1 p.2 := fun x ↦ by
    obtain ⟨i, a, ha⟩ := D.nonempty_of_mem (N.definedSet_mem x); exact ⟨⟨i, a⟩, ha⟩
  refine ⟨fun x ↦ DirectLim.mk F emb (Classical.choose (hex x)).1 (Classical.choose (hex x)).2,
    fun x j b hxb ↦ ?_, fun Ψ hΨ ↦ funext fun x ↦ ?_⟩
  · set p0 := Classical.choose (hex x)
    obtain ⟨k, hkj, hkp0⟩ := exists_ge_ge j p0.1
    obtain ⟨m, ⟨c, hmc⟩, hkm⟩ := D.exists_mem_ge (N.definedSet_mem x) k
    have hcb := ((directToPrefactorSystem F emb).consistent_iff_pmap (le_trans hkj hkm) c b).mpr
      (N.pmap_of_pmap (le_trans hkj hkm) hmc hxb)
    have hcp0 :=
      ((directToPrefactorSystem F emb).consistent_iff_pmap (le_trans hkp0 hkm) c p0.2).mpr
        (N.pmap_of_pmap (le_trans hkp0 hkm) hmc (Classical.choose_spec (hex x)))
    exact directSystem_consistent_trans F emb ((directToSystem F emb).consistent_symm hcp0) hcb
  · set p0 := Classical.choose (hex x)
    have hrel := hΨ x p0.1 p0.2 (Classical.choose_spec (hex x))
    exact Quotient.inductionOn (Ψ x) (fun ⟨_, _⟩ hrel ↦ Quotient.sound hrel) hrel

/-- Over a nonempty directed preorder `I`, `directLimFactorTarget F emb proj hpair D` is a factor
limit of `directFactorSystemOfDirectedSystem F emb proj hpair` for any test universe `w₂`. -/
theorem directLim_isFactorLimit [Nonempty I] (proj : CompProj (directToSystem F emb))
    (hpair : CompEmbProjPair (directToCompEmb F emb) proj) (D : PotentialFilter I) :
    IsFactorLimit.{u, v, max u v, w₂} (directLimFactorTarget F emb proj hpair D) :=
  fun K ↦ directLim_isPrefactorLimit.{u, v, w₂} F emb D K.toPrefactorTarget

/-- Equivalence between `DirectLim F emb` and `DynamicElement (directToSystem F emb) D`. -/
noncomputable def directLim_equiv_dynamicElement [Nonempty I] (D : PotentialFilter I) :
    DirectLim F emb ≃ DynamicElement (directToSystem F emb) D :=
  IsPrefactorLimit.uniqueEquivOfMax (directLim_isPrefactorLimit.{u, v, max u v} F emb D)
    (el_isPrefactorLimit.{u, v, max u v} (directToPrefactorSystem F emb) D)

end DirectLimits

/-- Canonical equivalence identifying Mathlib's `FunLike`-bundled `_root_.DirectLimit F f` with
`DirectLim F (fun ⦃i j⦄ h ↦ (f i j h : F i → F j))`. -/
def mathlibDirectLimitEquiv {I : Type u} [Preorder I] [IsDirectedOrder I] (F : I → Type v)
    {T : ∀ ⦃i j : I⦄, i ≤ j → Sort*} (f : ∀ i j (h : i ≤ j), T h)
    [∀ ⦃i j⦄ (h : i ≤ j), FunLike (T h) (F i) (F j)]
    [_root_.DirectedSystem F (f · · ·)] :
    _root_.DirectLimit F f ≃ DirectLim F (fun ⦃i j⦄ h ↦ (f i j h : F i → F j)) :=
  Quotient.congr (Equiv.refl (Σ i : I, F i)) fun x y ↦
    (directSystem_consistent_iff F (fun ⦃i j⦄ h ↦ (f i j h : F i → F j)) x.2 y.2).symm

/-! ### General Inverse Limits as Factor Limits -/

section InverseLimits

variable {I : Type u} [Preorder I] (F : I → Type v) (proj : ∀ ⦃i i' : I⦄, i ≤ i' → F i' → F i)

/-- The inverse limit (projective limit) carrier `lim←(M_I)` of a Mathlib `InverseSystem`. -/
def InverseLim : Type (max u v) :=
  {f : ∀ i : I, F i // ∀ ⦃i i' : I⦄ (h : i ≤ i'), proj h (f i') = f i}

@[ext]
theorem InverseLim.ext {F : I → Type v} {proj : ∀ ⦃i i' : I⦄, i ≤ i' → F i' → F i}
    {f g : InverseLim F proj} (h : ∀ i : I, f.1 i = g.1 i) :
    f = g :=
  Subtype.ext (funext h)

/-- Top-to-stage predecessor relation on `InverseLim F proj`: `f ↦ a_i` iff `f.1 i = a_i`. -/
def inverseLimPmap (f : InverseLim F proj) (i : I) (a : F i) : Prop := f.1 i = a

@[simp]
theorem inverseLimPmap_iff (f : InverseLim F proj) (i : I) (a : F i) :
    inverseLimPmap F proj f i a ↔ f.1 i = a := Iff.rfl

variable [_root_.InverseSystem proj]

/-- `(InverseLim F proj, inverseLimPmap F proj)` as a `PrefactorTarget` for
`inverseToPrefactorSystem F proj`. -/
@[reducible]
def inverseLimPrefactorTarget (D : PotentialFilter I) :
    PrefactorTarget.{u, v, max u v} (inverseToPrefactorSystem F proj) D where
  carrier := InverseLim F proj
  pmap := inverseLimPmap F proj
  definedSet_mem f := by
    rw [show {i : I | ∃ a : F i, inverseLimPmap F proj f i a} = Set.univ from
      Set.eq_univ_of_forall fun i ↦ ⟨f.1 i, rfl⟩]
    exact Filter.univ_mem
  pmap_of_pmap {f _ _} h {_ _} ha' ha := by exact ha' ▸ ha ▸ f.2 h

private lemma inverseSystem_proj_emb (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj))
    {i i' : I} (h : i ≤ i') (a : F i) : proj h (emb.emb h a) = a := by
  have hc := hpair h a
  rw [inverseToCompProj_proj] at hc
  exact (inverseSystem_isStandard F proj).consistent_iff_eq.mp hc

private lemma inverseSystem_proj_emb_unique (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj))
    (D : PotentialFilter I) {i j k₁ k₂ : I}
    (hik₁ : i ≤ k₁) (hjk₁ : j ≤ k₁) (hik₂ : i ≤ k₂) (hjk₂ : j ≤ k₂) (a : F i) :
    proj hjk₁ (emb.emb hik₁ a) = proj hjk₂ (emb.emb hik₂ a) := by
  obtain ⟨u, hk₁u, hk₂u⟩ := D.exists_ge_ge k₁ k₂
  have ht₁ := (inverseSystem_isStandard F proj).consistent_iff_eq.mp (emb.emb_trans hik₁ hk₁u a)
  have ht₂ := (inverseSystem_isStandard F proj).consistent_iff_eq.mp (emb.emb_trans hik₂ hk₂u a)
  calc
    proj hjk₁ (emb.emb hik₁ a)
        = proj hjk₁ (proj hk₁u (emb.emb hk₁u (emb.emb hik₁ a))) := by
          rw [inverseSystem_proj_emb F proj emb hpair hk₁u]
    _ = proj (le_trans hjk₁ hk₁u) (emb.emb (le_trans hik₁ hk₁u) a) := by
          rw [_root_.InverseSystem.map_map (f := proj), ht₁]
    _ = proj hjk₂ (proj hk₂u (emb.emb hk₂u (emb.emb hik₂ a))) := by
          rw [← ht₂, _root_.InverseSystem.map_map (f := proj)]
    _ = proj hjk₂ (emb.emb hik₂ a) := by rw [inverseSystem_proj_emb F proj emb hpair hk₂u]

/-- Canonical stage-to-limit embedding `F i → InverseLim F proj` from
`(emb, inverseToCompProj F proj)`. -/
noncomputable def inverseLimEmb (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj))
    (D : PotentialFilter I) (i : I) (a : F i) : InverseLim F proj :=
  ⟨fun j ↦ proj (D.exists_ge_ge i j).choose_spec.2 (emb.emb (D.exists_ge_ge i j).choose_spec.1 a),
   fun {j j'} h ↦ by
    rw [_root_.InverseSystem.map_map (f := proj)]
    exact inverseSystem_proj_emb_unique F proj emb hpair D
      (D.exists_ge_ge i j').choose_spec.1 (le_trans h (D.exists_ge_ge i j').choose_spec.2)
      (D.exists_ge_ge i j).choose_spec.1 (D.exists_ge_ge i j).choose_spec.2 a⟩

/-- `InverseLim F proj` equipped with `inverseLimEmb` and coordinate projections `fun i f ↦ f.1 i`
as a `FactorTarget` for `inverseFactorSystemOfInverseSystem F proj emb hpair`. -/
@[reducible]
noncomputable def inverseLimFactorTarget (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj)) (D : PotentialFilter I) :
    FactorTarget.{u, v, max u v} (inverseFactorSystemOfInverseSystem F proj emb hpair) D where
  toPrefactorTarget := inverseLimPrefactorTarget F proj D
  Emb := inverseLimEmb F proj emb hpair D
  Proj i f := f.1 i
  Emb_consistent {_ _ _} hab := by
    exact congrArg _ ((inverseSystem_isStandard F proj).consistent_iff_eq.mp hab)
  Emb_emb {_ i'} h a := by
    refine InverseLim.ext fun j ↦ ?_
    obtain ⟨k, hi'k, hjk⟩ := D.exists_ge_ge i' j
    have h1 := inverseSystem_proj_emb_unique F proj emb hpair D
      (D.exists_ge_ge i' j).choose_spec.1 (D.exists_ge_ge i' j).choose_spec.2 hi'k hjk
      (emb.emb h a)
    have h2 := inverseSystem_proj_emb_unique F proj emb hpair D
      (D.exists_ge_ge _ j).choose_spec.1 (D.exists_ge_ge _ j).choose_spec.2 (le_trans h hi'k)
      hjk a
    exact h1.trans ((congrArg (proj hjk)
      ((inverseSystem_isStandard F proj).consistent_iff_eq.mp
        (emb.emb_trans h hi'k a))).trans h2.symm)
  pmap_Emb {i' i} h {a' a} hp := by
    change (inverseLimEmb F proj emb hpair D i' a').1 i = a
    have h1 := inverseSystem_proj_emb_unique F proj emb hpair D
      (D.exists_ge_ge i' i).choose_spec.1 (D.exists_ge_ge i' i).choose_spec.2 (le_refl i') h a'
    exact h1.trans ((congrArg (proj h)
      ((inverseSystem_isStandard F proj).consistent_iff_eq.mp
        (emb.emb_refl i' a'))).trans hp)
  Proj_proj {i _} h f := by
    rw [inverseToCompProj_proj, f.2 h]
    exact (inverseToSystem F proj).consistent_refl (f.1 i)
  pmap_Proj {_ _} h {f _} hp := by exact (f.2 h).trans hp
  Proj_Emb_pair i a := by
    exact (inverseSystem_isStandard F proj).consistent_iff_eq.mpr <|
      (inverseSystem_proj_emb_unique F proj emb hpair D
        (D.exists_ge_ge i i).choose_spec.1 (D.exists_ge_ge i i).choose_spec.2
        (le_refl i) (le_refl i) a).trans
      (inverseSystem_proj_emb F proj emb hpair (le_refl i) a)

/-- Over a nonempty preorder `I`, `inverseLimPrefactorTarget F proj D` is a prefactor limit of
`inverseToPrefactorSystem F proj` against prefactor targets in any universe `w₂`. -/
theorem inverseLim_isPrefactorLimit [Nonempty I] (D : PotentialFilter I) :
    IsPrefactorLimit.{u, v, max u v, w₂} (inverseLimPrefactorTarget F proj D) := fun N ↦ by
  classical
  have hex : ∀ (x : N.carrier) (i : I), ∃ p : {p : Σ i' : I, F i' // i ≤ p.1},
      N.pmap x p.1.1 p.1.2 := fun x i ↦ by
    obtain ⟨i', ⟨a', ha'⟩, hii'⟩ := D.exists_mem_ge (N.definedSet_mem x) i
    exact ⟨⟨⟨i', a'⟩, hii'⟩, ha'⟩
  have hcoh : ∀ (x : N.carrier) {i₁ i₂ j₁ j₂ : I} (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂)
      (h12 : i₁ ≤ i₂) (a₁ : F j₁) (a₂ : F j₂),
      N.pmap x j₁ a₁ → N.pmap x j₂ a₂ → proj (le_trans h12 h₂) a₂ = proj h₁ a₁ := by
    intro x i₁ i₂ j₁ j₂ h₁ h₂ h12 a₁ a₂ ha₁ ha₂
    obtain ⟨u, hj₁u, hj₂u⟩ := D.exists_ge_ge j₁ j₂
    obtain ⟨k, ⟨c, hc⟩, huk⟩ := D.exists_mem_ge (N.definedSet_mem x) u
    have hc₁ : proj (le_trans hj₁u huk) c = a₁ := N.pmap_of_pmap (le_trans hj₁u huk) hc ha₁
    have hc₂ : proj (le_trans hj₂u huk) c = a₂ := N.pmap_of_pmap (le_trans hj₂u huk) hc ha₂
    calc
      proj (le_trans h12 h₂) a₂
          = proj (le_trans (le_trans h12 h₂) (le_trans hj₂u huk)) c := by
            rw [← hc₂, _root_.InverseSystem.map_map (f := proj)]
      _ = proj h₁ (proj (le_trans hj₁u huk) c) :=
            (_root_.InverseSystem.map_map (f := proj) _ _ _).symm
      _ = proj h₁ a₁ := by rw [hc₁]
  refine ⟨fun x ↦ ⟨fun i ↦ proj (Classical.choose (hex x i)).2
      (Classical.choose (hex x i)).1.2, fun {i i'} h ↦ ?_⟩,
    fun x i a hxa ↦ ?_, fun Ψ hΨ ↦ funext fun x ↦ InverseLim.ext fun i ↦ ?_⟩
  · rw [_root_.InverseSystem.map_map (f := proj)]
    exact hcoh x (Classical.choose (hex x i)).2 (Classical.choose (hex x i')).2 h _ _
      (Classical.choose_spec (hex x i)) (Classical.choose_spec (hex x i'))
  · have h := hcoh x (le_refl i) (Classical.choose (hex x i)).2 (le_refl i) a _
      hxa (Classical.choose_spec (hex x i))
    rwa [_root_.InverseSystem.map_self (f := proj)] at h
  · set p := Classical.choose (hex x i)
    rw [← (Ψ x).2 p.2, hΨ x p.1.1 p.1.2 (Classical.choose_spec (hex x i))]

/-- Over a nonempty preorder `I`, `inverseLimFactorTarget F proj emb hpair D` is a factor limit of
`inverseFactorSystemOfInverseSystem F proj emb hpair` for any test universe `w₂`. -/
theorem inverseLim_isFactorLimit [Nonempty I] (emb : CompEmb (inverseToSystem F proj))
    (hpair : CompEmbProjPair emb (inverseToCompProj F proj)) (D : PotentialFilter I) :
    IsFactorLimit.{u, v, max u v, w₂} (inverseLimFactorTarget F proj emb hpair D) :=
  fun K ↦ inverseLim_isPrefactorLimit.{u, v, w₂} F proj D K.toPrefactorTarget

end InverseLimits

/-! ### Stage Filter on `ℕ+` and Concrete Natural-Number Limits -/

/-- The tail potential filter on `ℕ+` with underlying filter `Filter.atTop`. -/
def natTailFilter : PotentialFilter ℕ+ where
  filter := Filter.atTop
  cofinal_of_mem {_} hH i := by
    obtain ⟨n, hn⟩ := Filter.mem_atTop_sets.mp hH
    exact ⟨max i n, hn _ (le_max_right i n), le_max_left i n⟩
  mem_of_nonempty_isUpperSet := fun {_} ⟨n, hn⟩ hup ↦
    Filter.mem_atTop_sets.mpr ⟨n, fun _ hnm ↦ hup hnm hn⟩

/-! #### Case 1: Limit `ℕ` of `natDirectFactorSystem` -/

/-- Top-to-stage predecessor relation for `ℕ` over `natDirectFactorSystem` (`m_i.1 = n`). -/
def natDirectPmap (n : ℕ) (i : ℕ+) (m : Fin i.1) : Prop := m.1 = n

@[simp]
theorem natDirectPmap_iff (n : ℕ) (i : ℕ+) (m : Fin i.1) :
    natDirectPmap n i m ↔ m.1 = n := Iff.rfl

/-- `(ℕ, natDirectPmap)` as a `PrefactorTarget` for `natDirectFactorSystem`. -/
@[reducible]
def natDirectPrefactorTarget (D : PotentialFilter ℕ+) :
    PrefactorTarget natDirectFactorSystem.toPrefactorSystem D where
  carrier := ℕ
  pmap := natDirectPmap
  definedSet_mem n :=
    D.mem_of_superset (D.ici_mem ⟨n + 1, Nat.succ_pos n⟩) fun _ hi ↦ ⟨⟨n, hi⟩, rfl⟩
  pmap_of_pmap {_ _ _} h {m' m} hm' hm :=
    (natDirectFactorSystem_pmap_iff h m' m).mpr (hm'.trans hm.symm)

/-- `(ℕ, natDirectPmap)` equipped with `Emb i m := m.1` and `Proj i n := ⟨min n (i.1 - 1), _⟩` as
a `FactorTarget` for `natDirectFactorSystem`. -/
@[reducible]
def natDirectFactorTarget (D : PotentialFilter ℕ+) :
    FactorTarget natDirectFactorSystem D where
  toPrefactorTarget := natDirectPrefactorTarget D
  Emb _ m := m.1
  Proj i n := ⟨min n (i.1 - 1), by have hi := i.2; omega⟩
  Emb_consistent {_ _ _} hab :=
    congrArg Fin.val ((natDirectFactorSystem_isStandard.consistent_iff_eq).mp hab)
  Emb_emb {_ _} _ _ := rfl
  pmap_Emb {_ _} h {a' a} hp := ((natDirectFactorSystem_pmap_iff h a' a).mp hp).symm
  Proj_proj {i i'} h n := by
    let m : ℕ := n
    refine (natDirectFactorSystem_isStandard.consistent_iff_eq).mpr (Fin.ext ?_)
    have hi : i.1 ≤ i'.1 := h; change min (min m (i'.1 - 1)) (i.1 - 1) = min m (i.1 - 1); omega
  pmap_Proj {i' i} h {n a_i} hp := by
    let m : ℕ := n; rw [natDirectFactorSystem_pmap_iff]
    have ha : a_i.1 < i.1 := a_i.2; have hi : i.1 ≤ i'.1 := h; have hpeq : a_i.1 = m := hp
    change min m (i'.1 - 1) = a_i.1; omega
  Proj_Emb_pair _ a :=
    (natDirectFactorSystem_isStandard.consistent_iff_eq).mpr
      (Fin.ext (Nat.min_eq_left (by have ha := a.2; omega)))

/-- Explicit equivalence between `DirectLim finStage natEmb` and `ℕ`. -/
def natDirectLimEquiv : DirectLim finStage natEmb ≃ ℕ where
  toFun := Quotient.lift (fun x ↦ x.2.1) fun x y hxy ↦ by
    obtain ⟨_, _, _, heq⟩ := (directSystem_consistent_iff finStage natEmb x.2 y.2).mp hxy
    exact congrArg Fin.val heq
  invFun n := DirectLim.mk finStage natEmb ⟨n + 1, Nat.succ_pos n⟩ ⟨n, Nat.lt_succ_self n⟩
  left_inv q := Quotient.inductionOn q fun ⟨i, m⟩ ↦
    Quotient.sound <| (directSystem_consistent_iff finStage natEmb _ _).mpr
      ⟨max ⟨m.1 + 1, Nat.succ_pos m.1⟩ i, le_max_left _ _, le_max_right _ _, Fin.ext rfl⟩
  right_inv _ := rfl

@[simp]
theorem natDirectLimEquiv_mk (i : ℕ+) (m : Fin i.1) :
    natDirectLimEquiv (DirectLim.mk finStage natEmb i m) = m.1 := rfl

@[simp]
theorem natDirectLimEquiv_symm_apply (n : ℕ) :
    natDirectLimEquiv.symm n =
      DirectLim.mk finStage natEmb ⟨n + 1, Nat.succ_pos n⟩ ⟨n, Nat.lt_succ_self n⟩ := rfl

/-- `natDirectLimEquiv` intertwines `directLimPmap finStage natEmb` and `natDirectPmap`. -/
theorem natDirectLimEquiv_pmap_iff (q : DirectLim finStage natEmb) (i : ℕ+) (m : Fin i.1) :
    natDirectPmap (natDirectLimEquiv q) i m ↔ directLimPmap finStage natEmb q i m :=
  Quotient.inductionOn q fun ⟨j, a⟩ ↦ by
    change m.1 = a.1 ↔ (directToSystem finStage natEmb).Consistent a m
    rw [directSystem_consistent_iff finStage natEmb]
    exact ⟨fun h ↦ ⟨max j i, le_max_left j i, le_max_right j i, Fin.ext h.symm⟩,
      fun ⟨_, _, _, heq⟩ ↦ (congrArg Fin.val heq).symm⟩

/-- `(ℕ, natDirectPmap)` is a prefactor limit of `natDirectFactorSystem` for any universe `w₂`. -/
theorem natDirect_isPrefactorLimit (D : PotentialFilter ℕ+) :
    IsPrefactorLimit.{0, 0, 0, w₂} (natDirectPrefactorTarget D) :=
  isPrefactorLimit_of_equiv (directLim_isPrefactorLimit.{0, 0, w₂} finStage natEmb D)
    natDirectLimEquiv natDirectLimEquiv_pmap_iff

/-- `natDirectFactorTarget D` is a factor limit of `natDirectFactorSystem` for any universe `w₂`. -/
theorem natDirect_isFactorLimit (D : PotentialFilter ℕ+) :
    IsFactorLimit.{0, 0, 0, w₂} (natDirectFactorTarget D) :=
  fun K ↦ natDirect_isPrefactorLimit.{w₂} D K.toPrefactorTarget

/-! #### Case 2: Limit `Option ℕ` (`ℕ_∞`) of `natInverseFactorSystem` -/

/-- Top-to-stage predecessor relation for `Option ℕ` (`ℕ_∞ = ℕ ∪ {∞}`) over
`natInverseFactorSystem`, where `some n` represents `n` and `none` represents `∞ = (0, 1, 2, …)`. -/
def natInversePmap : Option ℕ → ∀ i : ℕ+, Fin i.1 → Prop
  | some n, i, m => m.1 = min n (i.1 - 1)
  | none, i, m => m.1 = i.1 - 1

@[simp]
theorem natInversePmap_some (n : ℕ) (i : ℕ+) (m : Fin i.1) :
    natInversePmap (some n) i m ↔ m.1 = min n (i.1 - 1) := Iff.rfl

@[simp]
theorem natInversePmap_none (i : ℕ+) (m : Fin i.1) :
    natInversePmap none i m ↔ m.1 = i.1 - 1 := Iff.rfl

/-- Stage projection from `Option ℕ` (`ℕ_∞`) to `Fin i.1`. -/
def natInverseProj (i : ℕ+) : Option ℕ → Fin i.1
  | some n => ⟨min n (i.1 - 1), by have hi := i.2; omega⟩
  | none => ⟨i.1 - 1, by have hi := i.2; omega⟩

@[simp]
theorem natInverseProj_some_val (i : ℕ+) (n : ℕ) :
    (natInverseProj i (some n)).1 = min n (i.1 - 1) := rfl

@[simp]
theorem natInverseProj_none_val (i : ℕ+) : (natInverseProj i none).1 = i.1 - 1 := rfl

/-- `(Option ℕ, natInversePmap)` as a `PrefactorTarget` for `natInverseFactorSystem`. -/
@[reducible]
def natInversePrefactorTarget (D : PotentialFilter ℕ+) :
    PrefactorTarget natInverseFactorSystem.toPrefactorSystem D where
  carrier := Option ℕ
  pmap := natInversePmap
  definedSet_mem x := by
    rw [show {i : ℕ+ | ∃ m : Fin i.1, natInversePmap x i m} = Set.univ from
      Set.eq_univ_of_forall fun i ↦ ⟨natInverseProj i x, by cases x <;> rfl⟩]
    exact Filter.univ_mem
  pmap_of_pmap {x i' i} h {m' m} hm' hm := by
    rw [natInverseFactorSystem_pmap_iff]; have hi : i.1 ≤ i'.1 := h
    cases x with
    | some n => rw [natInversePmap_some] at hm' hm; omega
    | none => rw [natInversePmap_none] at hm' hm; omega

/-- `(Option ℕ, natInversePmap)` equipped with `Emb i m := some m.1` and `Proj := natInverseProj`
as a `FactorTarget` for `natInverseFactorSystem`. -/
@[reducible]
def natInverseFactorTarget (D : PotentialFilter ℕ+) :
    FactorTarget natInverseFactorSystem D where
  toPrefactorTarget := natInversePrefactorTarget D
  Emb _ m := some m.1
  Proj := natInverseProj
  Emb_consistent {_ _ _} hab :=
    congrArg (Option.some ∘ Fin.val) ((natInverseFactorSystem_isStandard.consistent_iff_eq).mp hab)
  Emb_emb {_ _} _ _ := rfl
  pmap_Emb {_ _} h {a' a} hp := ((natInverseFactorSystem_pmap_iff h a' a).mp hp).symm
  Proj_proj {i i'} h x := by
    refine (natInverseFactorSystem_isStandard.consistent_iff_eq).mpr (Fin.ext ?_)
    have hi : i.1 ≤ i'.1 := h; rw [inverseToCompProj_proj, natProj_val]
    cases x <;> simp only [natInverseProj_some_val, natInverseProj_none_val] <;> omega
  pmap_Proj {i' i} h {x a_i} hp := by
    rw [natInverseFactorSystem_pmap_iff]; have hi : i.1 ≤ i'.1 := h
    cases x with
    | some n => change a_i.1 = min n (i.1 - 1) at hp; rw [natInverseProj_some_val]; omega
    | none => change a_i.1 = i.1 - 1 at hp; rw [natInverseProj_none_val]; omega
  Proj_Emb_pair _ a :=
    (natInverseFactorSystem_isStandard.consistent_iff_eq).mpr
      (Fin.ext (Nat.min_eq_left (by have ha := a.2; omega)))

/-- Canonical compatible thread in `InverseLim finStage natProj` associated to `x : Option ℕ`,
mapping `some n` to `(min n (i - 1))_i` and `none` (`∞`) to `(i - 1)_i = (0, 1, 2, …)`. -/
def natInverseThread (x : Option ℕ) : InverseLim finStage natProj :=
  ⟨fun i ↦ natInverseProj i x, fun {i i'} h ↦ by
    ext; have hi : i.1 ≤ i'.1 := h; rw [natProj_val]
    cases x <;> simp only [natInverseProj_some_val, natInverseProj_none_val] <;> omega⟩

/-- Extract `some n` from a thread stabilizing below `i - 1`, or `none` (`∞`) for `(0, 1, 2, …)`. -/
noncomputable def natInverseOfThread (f : InverseLim finStage natProj) : Option ℕ :=
  @dite _ (∃ i : ℕ+, (f.1 i).1 < i.1 - 1) (Classical.propDecidable _)
    (fun h ↦ some (f.1 (Classical.choose h)).1) (fun _ ↦ none)

/-- Equivalence between `InverseLim finStage natProj` and `Option ℕ` (`ℕ_∞ = ℕ ∪ {∞}`). -/
noncomputable def natInverseLimEquiv : InverseLim finStage natProj ≃ Option ℕ where
  toFun := natInverseOfThread
  invFun := natInverseThread
  left_inv f := by
    classical
    ext j; dsimp only [natInverseOfThread, natInverseThread]
    by_cases h : ∃ i : ℕ+, (f.1 i).1 < i.1 - 1
    · rw [dite_eq_left h, natInverseProj_some_val]
      set i₀ := Classical.choose h
      have hn : (f.1 i₀).1 < i₀.1 - 1 := Classical.choose_spec h
      have h1 := congrArg Fin.val (f.2 (le_max_left i₀ j))
      have h2 := congrArg Fin.val (f.2 (le_max_right i₀ j))
      rw [natProj_val] at h1 h2; omega
    · rw [dite_eq_right h, natInverseProj_none_val]
      have hlt : (f.1 j).1 < j.1 := (f.1 j).2
      have hge : ¬ (f.1 j).1 < j.1 - 1 := fun hj ↦ h ⟨j, hj⟩
      omega
  right_inv x := by
    classical
    cases x with
    | none =>
      dsimp only [natInverseOfThread, natInverseThread]
      exact dite_eq_right fun ⟨i, hi⟩ ↦ by rw [natInverseProj_none_val] at hi; exact lt_irrefl _ hi
    | some n =>
      dsimp only [natInverseOfThread, natInverseThread]
      let i₁ : ℕ+ := ⟨n + 2, by omega⟩
      have hex : ∃ i : ℕ+, (natInverseProj i (some n)).1 < i.1 - 1 :=
        ⟨i₁, by change min n (n + 1) < n + 1; omega⟩
      rw [dite_eq_left hex]; have hs := Classical.choose_spec hex
      rw [natInverseProj_some_val] at hs ⊢; congr 1; omega

@[simp]
theorem natInverseLimEquiv_symm_apply (x : Option ℕ) :
    natInverseLimEquiv.symm x = natInverseThread x := rfl

/-- `natInverseLimEquiv` intertwines `inverseLimPmap finStage natProj` and `natInversePmap`. -/
theorem natInverseLimEquiv_pmap_iff (f : InverseLim finStage natProj)
    (i : ℕ+) (m : Fin i.1) :
    natInversePmap (natInverseLimEquiv f) i m ↔ inverseLimPmap finStage natProj f i m := by
  have hproj : (natInverseProj i (natInverseLimEquiv f)).1 = (f.1 i).1 :=
    congrArg (fun g : InverseLim finStage natProj ↦ (g.1 i).1)
      (natInverseLimEquiv.symm_apply_apply f)
  have h1 : natInversePmap (natInverseLimEquiv f) i m ↔
      m.1 = (natInverseProj i (natInverseLimEquiv f)).1 := by cases natInverseLimEquiv f <;> rfl
  rw [h1, hproj, inverseLimPmap_iff]
  exact ⟨fun hm ↦ Fin.ext hm.symm, fun hm ↦ (congrArg Fin.val hm).symm⟩

/-- `(Option ℕ, natInversePmap)` is a prefactor limit of `natInverseFactorSystem` for any `w₂`. -/
theorem natInverse_isPrefactorLimit (D : PotentialFilter ℕ+) :
    IsPrefactorLimit.{0, 0, 0, w₂} (natInversePrefactorTarget D) :=
  isPrefactorLimit_of_equiv (inverseLim_isPrefactorLimit.{0, 0, w₂} finStage natProj D)
    natInverseLimEquiv natInverseLimEquiv_pmap_iff

/-- `natInverseFactorTarget D` is a factor limit of `natInverseFactorSystem` for any `w₂`. -/
theorem natInverse_isFactorLimit (D : PotentialFilter ℕ+) :
    IsFactorLimit.{0, 0, 0, w₂} (natInverseFactorTarget D) :=
  fun K ↦ natInverse_isPrefactorLimit.{w₂} D K.toPrefactorTarget

/-! #### Case 3: Singleton Limit `Unit` of `natBothFactorSystem` -/

/-- Top-to-stage predecessor relation for the singleton limit `Unit` of `natBothFactorSystem`. -/
def natBothPmap : Unit → ∀ i : ℕ+, Fin i.1 → Prop := fun _ _ _ ↦ True

/-- `(Unit, natBothPmap)` as a `PrefactorTarget` for `natBothFactorSystem`. -/
@[reducible]
def natBothPrefactorTarget (D : PotentialFilter ℕ+) :
    PrefactorTarget natBothFactorSystem.toPrefactorSystem D where
  carrier := Unit
  pmap := natBothPmap
  definedSet_mem u := by
    rw [show {i : ℕ+ | ∃ m : Fin i.1, natBothPmap u i m} = Set.univ from
      Set.eq_univ_of_forall fun i ↦ ⟨⟨0, i.2⟩, trivial⟩]
    exact Filter.univ_mem
  pmap_of_pmap {_ _ _} _ {_ _} _ _ := trivial

/-- `(Unit, natBothPmap)` with `Emb _ _ := ()` and `Proj i _ := ⟨0, i.2⟩` as a `FactorTarget`. -/
@[reducible]
def natBothFactorTarget (D : PotentialFilter ℕ+) :
    FactorTarget natBothFactorSystem D where
  toPrefactorTarget := natBothPrefactorTarget D
  Emb _ _ := ()
  Proj i _ := ⟨0, i.2⟩
  Emb_consistent {_ _ _} _ := rfl
  Emb_emb {_ _} _ _ := rfl
  pmap_Emb {_ _} _ {_ _} _ := trivial
  Proj_proj {i _} _ _ := ⟨i, le_refl i, le_refl i, ⟨0, i.2⟩, trivial, trivial⟩
  pmap_Proj {_ _} _ {_ _} _ := trivial
  Proj_Emb_pair i a := ⟨i, le_refl i, le_refl i, a, trivial, trivial⟩

/-- `(Unit, natBothPmap)` is a prefactor limit of `natBothFactorSystem` for any universe `w₂`. -/
theorem natBoth_isPrefactorLimit (D : PotentialFilter ℕ+) :
    IsPrefactorLimit.{0, 0, 0, w₂} (natBothPrefactorTarget D) :=
  fun _ ↦ ⟨fun _ ↦ (), fun _ _ _ _ ↦ trivial, fun _ _ ↦ funext fun _ ↦ Subsingleton.elim _ _⟩

/-- `natBothFactorTarget D` is a factor limit of `natBothFactorSystem` for any universe `w₂`. -/
theorem natBoth_isFactorLimit (D : PotentialFilter ℕ+) :
    IsFactorLimit.{0, 0, 0, w₂} (natBothFactorTarget D) :=
  fun K ↦ natBoth_isPrefactorLimit.{w₂} D K.toPrefactorTarget

/-- `Unit` is not equivalent to the direct limit `DirectLim finStage natEmb`. -/
theorem natBoth_not_equiv_directLim : IsEmpty (Unit ≃ DirectLim finStage natEmb) :=
  ⟨fun e ↦ Nat.zero_ne_one ((e.trans natDirectLimEquiv).symm.injective
    (Subsingleton.elim _ _))⟩

/-- `Unit` is not equivalent to the inverse limit `InverseLim finStage natProj`. -/
theorem natBoth_not_equiv_inverseLim : IsEmpty (Unit ≃ InverseLim finStage natProj) :=
  ⟨fun e ↦ Option.some_ne_none 0 (((e.trans natInverseLimEquiv).symm.injective
    (Subsingleton.elim _ _)).symm)⟩

end Papers.arxiv_2407_00220
