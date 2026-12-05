module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.MooreInterval
public import TauCeti.Topology.PathSpace.Moore

/-!
# Cubical Moore Paths `Path_n X a b` and Strictly Associative Multiplications

Formalizes the space `MooreCubePath n X a b` of fixed-integer-length cubical Moore paths on
`[0, n]`, its canonical homeomorphism with the corresponding fixed-length subspace of
`TauCeti.MoorePath X`, strict path concatenation and associativity, left/right whiskering with
strict distributivity over concatenation, and the standing `IsStrictlyAssociativeMul` setting from
the Prelude and Interlude of Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`).

## Main declarations

* `MooreCubePath`: continuous maps `[0, n] → X` with endpoints `a` and `b`, carrying the
  compact-open subspace topology from `C(MooreInterval n, X)`.
* `MooreCubePath.moorePathHomeomorph`: canonical homeomorphism with
  `{γ : TauCeti.MoorePath X // γ.length = n ∧ γ.source = a ∧ γ.target = b}`.
* `MooreCubePath.comp`, `MooreCubePath.comp_assoc`: concatenation and associativity.
* `MooreCubePath.whiskerLeft`, `MooreCubePath.whiskerRight`, `MooreCubePath.whiskerLeft_comp`,
  `MooreCubePath.whiskerRight_comp`: whiskering and strict distributivity over concatenation.
* `IsStrictlyAssociativeMul`: standing topological strictly associative multiplication setting.

## Source correspondence

* Prelude (`main.tex`, lines 350–352): `IsStrictlyAssociativeMul`,
  `instIsStrictlyAssociativeMulOfSemigroup`.
* Interlude (`main.tex`, lines 593–598): `MooreCubePath`, `MooreCubePath.moorePathHomeomorph`,
  `MooreCubePath.comp`, `MooreCubePath.comp_assoc`, `MooreCubePath.whiskerLeft`,
  `MooreCubePath.whiskerRight`, `MooreCubePath.whiskerLeft_comp`,
  `MooreCubePath.whiskerRight_comp`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2407_10891

public noncomputable section

open scoped NNReal Topology

universe u v w

/-! ### Cubical Moore paths `Path_n X a b` -/

/-- The space `Path_n X a b` of cubical Moore paths of integer length `n` from `a` to `b` in a
topological space `X`: continuous maps `γ : [0, n] → X` with `γ 0 = a` and `γ n = b`, carrying
the subspace topology inherited from the compact-open topology on `C(MooreInterval n, X)`. -/
structure MooreCubePath (n : ℕ) (X : Type u) [TopologicalSpace X] (a b : X) extends
    C(MooreInterval n, X) where
  /-- The path starts at `a` at time `0`. -/
  source_eq : toContinuousMap (MooreInterval.zero n) = a
  /-- The path ends at `b` at time `n`. -/
  target_eq : toContinuousMap (MooreInterval.last n) = b

namespace MooreCubePath

section TopologyAndEquiv

variable {n m k : ℕ} {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z] {a b c d : X}

/-- Function-like coercion evaluating a cubical Moore path on `MooreInterval n`. -/
instance instFunLike : DFunLike (MooreCubePath n X a b) (MooreInterval n) (fun _ ↦ X) where
  coe α := α.toContinuousMap
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    congr
    exact ContinuousMap.ext (congrFun h)

/-- Every cubical Moore path is continuous on `MooreInterval n`. -/
instance instContinuousMapClass :
    ContinuousMapClass (MooreCubePath n X a b) (MooreInterval n) X where
  map_continuous α := α.toContinuousMap.continuous

@[simp] theorem coe_toContinuousMap (α : MooreCubePath n X a b) : ⇑α.toContinuousMap = ⇑α := rfl

@[simp, grind =] theorem toContinuousMap_apply (α : MooreCubePath n X a b) (t : MooreInterval n) :
    α.toContinuousMap t = α t := rfl

@[simp] theorem coe_mk (f : C(MooreInterval n, X)) (hs : f (MooreInterval.zero n) = a)
    (ht : f (MooreInterval.last n) = b) : ⇑(mk f hs ht) = ⇑f := rfl

@[ext] theorem ext {α β : MooreCubePath n X a b} (h : ∀ t, α t = β t) : α = β :=
  DFunLike.ext _ _ h

@[simp, grind =] theorem apply_zero (α : MooreCubePath n X a b) : α (MooreInterval.zero n) = a :=
  α.source_eq

@[simp, grind =] theorem apply_last (α : MooreCubePath n X a b) : α (MooreInterval.last n) = b :=
  α.target_eq

/-- Subspace topology on `MooreCubePath n X a b` induced by `toContinuousMap` from the
compact-open topology on `C(MooreInterval n, X)`. -/
instance instTopologicalSpace : TopologicalSpace (MooreCubePath n X a b) :=
  TopologicalSpace.induced toContinuousMap inferInstance

theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : MooreCubePath n X a b → C(MooreInterval n, X)) := by
  rintro ⟨f, _, _⟩ ⟨g, _, _⟩ rfl; rfl

/-- Inclusion into `C(MooreInterval n, X)` is a topological embedding. -/
theorem isEmbedding_toContinuousMap :
    Topology.IsEmbedding (toContinuousMap : MooreCubePath n X a b → C(MooreInterval n, X)) :=
  ⟨⟨rfl⟩, toContinuousMap_injective⟩

@[fun_prop] theorem continuous_toContinuousMap :
    Continuous (toContinuousMap : MooreCubePath n X a b → C(MooreInterval n, X)) :=
  isEmbedding_toContinuousMap.continuous

/-- Joint continuity of path evaluation `(α, t) ↦ α t` using local compactness of `[0, n]`. -/
theorem continuous_eval :
    Continuous fun p : MooreCubePath n X a b × MooreInterval n ↦ p.1 p.2 :=
  (ContinuousEval.continuous_eval (F := C(MooreInterval n, X))).comp
    (continuous_toContinuousMap.prodMap continuous_id)

/-- Continuity of composed cubical Moore path evaluation `z ↦ f z (g z)`. -/
@[fun_prop] theorem continuous_eval_comp
    {f : Z → MooreCubePath n X a b} {g : Z → MooreInterval n}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z ↦ f z (g z) :=
  continuous_eval.comp (hf.prodMk hg)

/-- A map into `MooreCubePath n X a b` is continuous if and only if its uncurried evaluation
`Z × MooreInterval n → X` is jointly continuous. -/
theorem continuous_iff {f : Z → MooreCubePath n X a b} :
    Continuous f ↔ Continuous fun p : Z × MooreInterval n ↦ f p.1 p.2 := by
  refine ⟨fun hf ↦ continuous_eval.comp (hf.prodMap continuous_id), fun hf ↦ ?_⟩
  rw [isEmbedding_toContinuousMap.continuous_iff]
  exact ContinuousMap.continuous_of_continuous_uncurry _ hf

/-! #### Bridge to `TauCeti.MoorePath` -/

/-- Extending a cubical Moore path on `[0, n]` to a stopped `TauCeti.MoorePath` of duration `n` on
`[0, ∞)` by clamping `t ↦ min t n`. -/
def toMoorePath (α : MooreCubePath n X a b) : TauCeti.MoorePath X where
  toContinuousMap :=
    α.toContinuousMap.comp ⟨MooreInterval.clampNNReal n, MooreInterval.continuous_clampNNReal n⟩
  length := (n : ℝ≥0)
  apply_of_length_le' _ ht := by simp [MooreInterval.clampNNReal_of_ge ht]

theorem toMoorePath_def (α : MooreCubePath n X a b) (t : ℝ≥0) :
    toMoorePath α t = α (MooreInterval.clampNNReal n t) := by rfl

@[simp, grind =] theorem toMoorePath_apply (α : MooreCubePath n X a b) (t : ℝ≥0) :
    toMoorePath α t = α (MooreInterval.clampNNReal n t) := by rfl

@[simp, grind =] theorem length_toMoorePath (α : MooreCubePath n X a b) :
    (toMoorePath α).length = (n : ℝ≥0) := by rfl

@[simp, grind =] theorem source_toMoorePath (α : MooreCubePath n X a b) :
    (toMoorePath α).source = a := by
  rw [TauCeti.MoorePath.source_def, toMoorePath_apply, MooreInterval.clampNNReal_zero, apply_zero]

@[simp, grind =] theorem target_toMoorePath (α : MooreCubePath n X a b) :
    (toMoorePath α).target = b := by
  rw [TauCeti.MoorePath.target_def, length_toMoorePath, toMoorePath_apply,
    MooreInterval.clampNNReal_of_ge le_rfl, apply_last]

@[fun_prop] theorem continuous_toMoorePath :
    Continuous (toMoorePath : MooreCubePath n X a b → TauCeti.MoorePath X) := by
  refine TauCeti.MoorePath.continuous_iff.2 ⟨continuous_const, ?_⟩
  simp only [toMoorePath_apply]
  fun_prop

/-- Restricting a `TauCeti.MoorePath` of length `n` with endpoints `a` and `b` to `[0, n]`. -/
def ofMoorePath (γ : TauCeti.MoorePath X) (hL : γ.length = (n : ℝ≥0)) (hs : γ.source = a)
    (ht : γ.target = b) : MooreCubePath n X a b where
  toContinuousMap :=
    γ.toContinuousMap.comp ⟨MooreInterval.toNNReal, MooreInterval.continuous_toNNReal⟩
  source_eq := by
    change γ (MooreInterval.toNNReal (MooreInterval.zero n)) = a
    rw [MooreInterval.toNNReal_zero, ← TauCeti.MoorePath.source_def, hs]
  target_eq := by
    change γ (MooreInterval.toNNReal (MooreInterval.last n)) = b
    rw [MooreInterval.toNNReal_last, ← hL, ← TauCeti.MoorePath.target_def, ht]

theorem ofMoorePath_def (γ : TauCeti.MoorePath X) (hL : γ.length = (n : ℝ≥0))
    (hs : γ.source = a) (ht : γ.target = b) (t : MooreInterval n) :
    ofMoorePath γ hL hs ht t = γ (MooreInterval.toNNReal t) := by rfl

@[simp, grind =] theorem ofMoorePath_apply (γ : TauCeti.MoorePath X) (hL : γ.length = (n : ℝ≥0))
    (hs : γ.source = a) (ht : γ.target = b) (t : MooreInterval n) :
    ofMoorePath γ hL hs ht t = γ (MooreInterval.toNNReal t) := by rfl

variable (n X a b) in
/-- `MooreCubePath n X a b` is canonically homeomorphic to the subspace of `TauCeti.MoorePath X`
consisting of Moore paths of length `n` with source `a` and target `b`. -/
def moorePathHomeomorph :
    MooreCubePath n X a b ≃ₜ
      {γ : TauCeti.MoorePath X // γ.length = (n : ℝ≥0) ∧ γ.source = a ∧ γ.target = b} where
  toFun α := ⟨toMoorePath α, length_toMoorePath α, source_toMoorePath α, target_toMoorePath α⟩
  invFun γ := ofMoorePath γ.1 γ.2.1 γ.2.2.1 γ.2.2.2
  left_inv α := ext fun t ↦ by simp
  right_inv := by
    rintro ⟨γ, hL, hs, ht⟩
    refine Subtype.ext (TauCeti.MoorePath.ext hL.symm fun t ↦ ?_)
    change γ (MooreInterval.toNNReal (MooreInterval.clampNNReal n t)) = γ t
    rw [MooreInterval.toNNReal_clampNNReal, ← hL, γ.apply_min_length]
  continuous_toFun := continuous_toMoorePath.subtype_mk _
  continuous_invFun := by
    refine continuous_iff.2 ?_
    change Continuous fun p :
        {γ : TauCeti.MoorePath X // γ.length = (n : ℝ≥0) ∧ γ.source = a ∧ γ.target = b} ×
          MooreInterval n ↦ p.1.1 (MooreInterval.toNNReal p.2)
    exact TauCeti.MoorePath.continuous_eval.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (MooreInterval.continuous_toNNReal.comp continuous_snd))

@[simp, grind =] theorem coe_moorePathHomeomorph_apply (α : MooreCubePath n X a b) :
    ((moorePathHomeomorph n X a b α :
      {γ : TauCeti.MoorePath X // γ.length = (n : ℝ≥0) ∧ γ.source = a ∧ γ.target = b}) :
      TauCeti.MoorePath X) = toMoorePath α := by rfl

@[simp, grind =] theorem moorePathHomeomorph_symm_apply
    (γ : {γ : TauCeti.MoorePath X // γ.length = (n : ℝ≥0) ∧ γ.source = a ∧ γ.target = b}) :
    (moorePathHomeomorph n X a b).symm γ = ofMoorePath γ.1 γ.2.1 γ.2.2.1 γ.2.2.2 := by rfl

end TopologyAndEquiv

section Operations

variable {n m k : ℕ} {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
  {Z : Type w} [TopologicalSpace Z] {a b c d : X}

/-- The constant cubical Moore path of length `n` at `a`. -/
def const (n : ℕ) (a : X) : MooreCubePath n X a a where
  toContinuousMap := ContinuousMap.const (MooreInterval n) a
  source_eq := rfl
  target_eq := rfl

theorem const_def (n : ℕ) (a : X) :
    const n a = ⟨ContinuousMap.const (MooreInterval n) a, rfl, rfl⟩ := by rfl

@[simp, grind =] theorem const_apply (n : ℕ) (a : X) (t : MooreInterval n) :
    const n a t = a := by rfl

/-- The reflexive cubical Moore path of length `0` at `a`. -/
def refl (a : X) : MooreCubePath 0 X a a := const 0 a

theorem refl_def (a : X) : refl a = const 0 a := by rfl

@[simp, grind =] theorem refl_apply (a : X) (t : MooreInterval 0) : refl a t = a := by rfl

/-- Every cubical Moore path of length `0` from `a` to `a` equals `refl a`. -/
theorem eq_refl (α : MooreCubePath 0 X a a) : α = refl a := by
  ext t; rw [MooreInterval.eq_zero_of_zero t, apply_zero, refl_apply]

/-- Time-reversal `t ↦ α (n - t)` of a cubical Moore path. -/
def symm (α : MooreCubePath n X a b) : MooreCubePath n X b a where
  toContinuousMap := α.toContinuousMap.comp ⟨MooreInterval.rev, MooreInterval.continuous_rev⟩
  source_eq := by simp
  target_eq := by simp

theorem symm_def (α : MooreCubePath n X a b) (t : MooreInterval n) :
    α.symm t = α (MooreInterval.rev t) := by rfl

@[simp, grind =] theorem symm_apply (α : MooreCubePath n X a b) (t : MooreInterval n) :
    α.symm t = α (MooreInterval.rev t) := by rfl

@[simp, grind =] theorem symm_symm (α : MooreCubePath n X a b) : α.symm.symm = α :=
  ext fun t ↦ by simp

@[simp, grind =] theorem symm_const (n : ℕ) (a : X) : (const n a).symm = const n a :=
  ext fun _ ↦ by simp

@[simp, grind =] theorem symm_refl (a : X) : (refl a).symm = refl a := ext fun _ ↦ by simp

@[fun_prop] theorem continuous_symm :
    Continuous (symm : MooreCubePath n X a b → MooreCubePath n X b a) := by
  refine continuous_iff.2 ?_; simp only [symm_apply]; fun_prop

variable (n X a b) in
/-- Path reversal as a self-inverse homeomorphism
`MooreCubePath n X a b ≃ₜ MooreCubePath n X b a`. -/
def symmHomeomorph : MooreCubePath n X a b ≃ₜ MooreCubePath n X b a where
  toFun := symm
  invFun := symm
  left_inv := symm_symm
  right_inv := symm_symm
  continuous_toFun := continuous_symm
  continuous_invFun := continuous_symm

@[simp, grind =] theorem symmHomeomorph_apply (α : MooreCubePath n X a b) :
    symmHomeomorph n X a b α = α.symm := by rfl

variable (n X a b) in
@[simp, grind =] theorem symmHomeomorph_symm :
    (symmHomeomorph n X a b).symm = symmHomeomorph n X b a := by rfl

/-- Homeomorphism of cubical Moore path spaces along equalities of lengths and endpoints. -/
protected def cast {n m : ℕ} {a₁ a₂ b₁ b₂ : X} (hn : n = m) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    MooreCubePath n X a₁ b₁ ≃ₜ MooreCubePath m X a₂ b₂ where
  toFun α :=
    { toContinuousMap := α.toContinuousMap.comp (MooreInterval.castHomeomorph hn.symm)
      source_eq := by simp [ha]
      target_eq := by simp [hb] }
  invFun β :=
    { toContinuousMap := β.toContinuousMap.comp (MooreInterval.castHomeomorph hn)
      source_eq := by simp [ha.symm]
      target_eq := by simp [hb.symm] }
  left_inv α := ext fun t ↦ by
    change α (MooreInterval.castHomeomorph hn.symm (MooreInterval.castHomeomorph hn t)) = α t
    congr 1; apply MooreInterval.ext; simp
  right_inv β := ext fun t ↦ by
    change β (MooreInterval.castHomeomorph hn (MooreInterval.castHomeomorph hn.symm t)) = β t
    congr 1; apply MooreInterval.ext; simp
  continuous_toFun := by
    refine continuous_iff.2 ?_
    change Continuous fun p : MooreCubePath n X a₁ b₁ × MooreInterval m ↦
      p.1 (MooreInterval.castHomeomorph hn.symm p.2)
    fun_prop
  continuous_invFun := by
    refine continuous_iff.2 ?_
    change Continuous fun p : MooreCubePath m X a₂ b₂ × MooreInterval n ↦
      p.1 (MooreInterval.castHomeomorph hn p.2)
    fun_prop

@[simp, grind =] theorem cast_apply {n m : ℕ} {a₁ a₂ b₁ b₂ : X}
    (hn : n = m) (ha : a₁ = a₂) (hb : b₁ = b₂)
    (α : MooreCubePath n X a₁ b₁) (t : MooreInterval m) :
    MooreCubePath.cast hn ha hb α t = α (MooreInterval.castHomeomorph hn.symm t) := by rfl

@[simp, grind =] theorem cast_symm {n m : ℕ} {a₁ a₂ b₁ b₂ : X}
    (hn : n = m) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    (MooreCubePath.cast hn ha hb :
      MooreCubePath n X a₁ b₁ ≃ₜ MooreCubePath m X a₂ b₂).symm =
      MooreCubePath.cast hn.symm ha.symm hb.symm := by rfl

@[simp, grind =] theorem cast_rfl (α : MooreCubePath n X a b) :
    MooreCubePath.cast rfl rfl rfl α = α := by
  ext t; rw [cast_apply]; congr 1; apply MooreInterval.ext; simp

@[simp, grind =] theorem cast_trans {n₁ n₂ n₃ : ℕ} {a₁ a₂ a₃ b₁ b₂ b₃ : X}
    (hn₁ : n₁ = n₂) (ha₁ : a₁ = a₂) (hb₁ : b₁ = b₂)
    (hn₂ : n₂ = n₃) (ha₂ : a₂ = a₃) (hb₂ : b₂ = b₃) (α : MooreCubePath n₁ X a₁ b₁) :
    MooreCubePath.cast hn₂ ha₂ hb₂ (MooreCubePath.cast hn₁ ha₁ hb₁ α) =
      MooreCubePath.cast (hn₁.trans hn₂) (ha₁.trans ha₂) (hb₁.trans hb₂) α := by
  ext t; simp only [cast_apply]; congr 1; apply MooreInterval.ext; simp

/-! #### Concatenation `comp` (`·`) -/

/-- Concatenation (`·`) of cubical Moore paths `α : MooreCubePath n X a b` and
`β : MooreCubePath m X b c`, producing a path of length `n + m` from `a` to `c` without
reparametrization. -/
def comp (α : MooreCubePath n X a b) (β : MooreCubePath m X b c) :
    MooreCubePath (n + m) X a c where
  toContinuousMap :=
    { toFun := fun t ↦
        if (t : ℝ) ≤ (n : ℝ) then α (MooreInterval.leftProj n m t)
        else β (MooreInterval.rightProj n m t)
      continuous_toFun := by
        refine Continuous.if_le (by fun_prop) (by fun_prop)
          MooreInterval.continuous_coe continuous_const fun t ht ↦ ?_
        rw [MooreInterval.leftProj_of_ge ht.ge, MooreInterval.rightProj_of_le ht.le,
          apply_last, apply_zero] }
  source_eq := by
    simp only [ContinuousMap.coe_mk, MooreInterval.coe_zero, Nat.cast_nonneg, ↓reduceIte,
      MooreInterval.leftProj_zero, apply_zero]
  target_eq := by
    simp only [ContinuousMap.coe_mk, MooreInterval.coe_last]
    split_ifs with h
    · have hm0 : m = 0 := by
        have h' : n + m ≤ n := by exact_mod_cast h
        omega
      subst hm0
      rw [MooreInterval.leftProj_of_ge (by simp), apply_last]
      exact β.apply_zero.symm.trans ((congrArg β (Subsingleton.elim _ _)).trans β.apply_last)
    · rw [MooreInterval.rightProj_last, apply_last]

theorem comp_def (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    (t : MooreInterval (n + m)) :
    α.comp β t =
      if (t : ℝ) ≤ (n : ℝ) then α (MooreInterval.leftProj n m t)
      else β (MooreInterval.rightProj n m t) := by rfl

theorem comp_apply_of_le (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    {t : MooreInterval (n + m)} (ht : (t : ℝ) ≤ (n : ℝ)) :
    α.comp β t = α (MooreInterval.leftProj n m t) := by rw [comp_def, ite_eq_left ht]

theorem comp_apply_mkReal_of_le (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    {t : MooreInterval (n + m)} (ht : (t : ℝ) ≤ (n : ℝ)) :
    α.comp β t = α (MooreInterval.mkReal (t : ℝ) t.nonneg ht) := by
  rw [comp_apply_of_le α β ht, MooreInterval.leftProj_of_le ht]

theorem comp_apply_of_ge (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    {t : MooreInterval (n + m)} (ht : (n : ℝ) ≤ (t : ℝ)) :
    α.comp β t = β (MooreInterval.rightProj n m t) := by
  rw [comp_def]; split_ifs with h
  · rw [MooreInterval.leftProj_of_ge ht, MooreInterval.rightProj_of_le h, apply_last, apply_zero]
  · rfl

@[simp, grind =] theorem comp_apply_inl (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    (t : MooreInterval n) : α.comp β (MooreInterval.inl n m t) = α t := by
  rw [comp_apply_of_le α β (by simpa using t.le_natCast), MooreInterval.leftProj_inl]

@[simp, grind =] theorem comp_apply_inr (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    (t : MooreInterval m) : α.comp β (MooreInterval.inr n m t) = β t := by
  have ht : (n : ℝ) ≤ (MooreInterval.inr n m t : ℝ) := by simp [t.nonneg]
  rw [comp_apply_of_ge α β ht, MooreInterval.rightProj_inr]

/-- Joint continuity of composed cubical Moore path concatenation `z ↦ (f z).comp (g z)`. -/
@[fun_prop] theorem continuous_comp_apply
    {f : Z → MooreCubePath n X a b} {g : Z → MooreCubePath m X b c}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z ↦ (f z).comp (g z) := by
  refine continuous_iff.2 ?_; simp only [comp_def]
  refine Continuous.if_le (by fun_prop) (by fun_prop)
    (MooreInterval.continuous_coe.comp continuous_snd) continuous_const fun p hp ↦ ?_
  rw [MooreInterval.leftProj_of_ge hp.ge, MooreInterval.rightProj_of_le hp.le,
    apply_last, apply_zero]

@[fun_prop] theorem continuous_comp :
    Continuous fun p : MooreCubePath n X a b × MooreCubePath m X b c ↦ p.1.comp p.2 :=
  continuous_comp_apply continuous_fst continuous_snd

/-- Pointwise associativity of cubical Moore path concatenation at identical real times in
`[0, n + m + k]`. -/
theorem comp_assoc_apply (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    (γ : MooreCubePath k X c d) (t₁ : MooreInterval ((n + m) + k))
    (t₂ : MooreInterval (n + (m + k))) (ht : (t₁ : ℝ) = (t₂ : ℝ)) :
    (α.comp β).comp γ t₁ = α.comp (β.comp γ) t₂ := by
  rcases le_total (t₂ : ℝ) (n : ℝ) with h1 | h1
  · have h1' : (t₁ : ℝ) ≤ ((n + m : ℕ) : ℝ) := by
      rw [ht]; exact h1.trans (by exact_mod_cast Nat.le_add_right n m)
    have h1_left : (MooreInterval.leftProj (n + m) k t₁ : ℝ) ≤ (n : ℝ) := by
      rw [MooreInterval.coe_leftProj, min_eq_left h1', ht]; exact h1
    rw [comp_apply_of_le (α.comp β) γ h1', comp_apply_of_le α β h1_left,
      comp_apply_of_le α (β.comp γ) h1]
    congr 1; apply MooreInterval.ext
    rw [MooreInterval.coe_leftProj, MooreInterval.coe_leftProj, min_eq_left h1', ht,
      min_eq_left h1, MooreInterval.coe_leftProj, min_eq_left h1]
  · rw [comp_apply_of_ge α (β.comp γ) h1]
    rcases le_total (t₁ : ℝ) ((n + m : ℕ) : ℝ) with h2 | h2
    · have h1_left : (n : ℝ) ≤ (MooreInterval.leftProj (n + m) k t₁ : ℝ) := by
        rw [MooreInterval.coe_leftProj, min_eq_left h2, ht]; exact h1
      rw [comp_apply_of_le (α.comp β) γ h2, comp_apply_of_ge α β h1_left]
      have hle : (MooreInterval.rightProj n (m + k) t₂ : ℝ) ≤ (m : ℝ) := by
        rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 h1)]
        have h2' : (t₂ : ℝ) ≤ (n : ℝ) + (m : ℝ) := by rw [← ht]; exact_mod_cast h2
        linarith
      rw [comp_apply_of_le β γ hle]
      congr 1; apply MooreInterval.ext
      rw [MooreInterval.coe_rightProj, MooreInterval.coe_leftProj, min_eq_left h2,
        MooreInterval.coe_leftProj, MooreInterval.coe_rightProj,
        max_eq_left (sub_nonneg.2 h1), ht, min_eq_left (by
          have h2' : (t₂ : ℝ) ≤ (n : ℝ) + (m : ℝ) := by rw [← ht]; exact_mod_cast h2
          linarith), max_eq_left (sub_nonneg.2 h1)]
    · rw [comp_apply_of_ge (α.comp β) γ h2]
      have hge : (m : ℝ) ≤ (MooreInterval.rightProj n (m + k) t₂ : ℝ) := by
        rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 h1)]
        have h2' : (n : ℝ) + (m : ℝ) ≤ (t₂ : ℝ) := by rw [← ht]; exact_mod_cast h2
        linarith
      rw [comp_apply_of_ge β γ hge]
      congr 1; apply MooreInterval.ext
      rw [MooreInterval.coe_rightProj, MooreInterval.coe_rightProj, MooreInterval.coe_rightProj,
        max_eq_left (sub_nonneg.2 h1)]
      push_cast; rw [ht, sub_sub]

/-- Associativity of cubical Moore path concatenation along `Nat.add_assoc n m k`. -/
theorem comp_assoc (α : MooreCubePath n X a b) (β : MooreCubePath m X b c)
    (γ : MooreCubePath k X c d) :
    MooreCubePath.cast (Nat.add_assoc n m k) rfl rfl ((α.comp β).comp γ) =
      α.comp (β.comp γ) :=
  ext fun t ↦ by
    rw [cast_apply]
    exact comp_assoc_apply α β γ _ t (MooreInterval.coe_castHomeomorph _ t)

/-- Left unit law for `refl a` under concatenation along `Nat.zero_add n`. -/
@[simp] theorem refl_comp (α : MooreCubePath n X a b) :
    MooreCubePath.cast (Nat.zero_add n) rfl rfl ((refl a).comp α) = α := by
  ext t
  rw [cast_apply]
  have hge : ((0 : ℕ) : ℝ) ≤ (MooreInterval.castHomeomorph (Nat.zero_add n).symm t : ℝ) := by
    simpa using t.nonneg
  rw [comp_apply_of_ge (refl a) α hge]
  congr 1; apply MooreInterval.ext; simp [t.nonneg]

/-- Right unit law for `refl b` under concatenation (`n + 0 = n` definitionally). -/
@[simp] theorem comp_refl (α : MooreCubePath n X a b) : α.comp (refl b) = α := by
  ext t
  rw [comp_apply_of_le α (refl b) t.le_natCast]
  congr 1; exact MooreInterval.ext (by simpa using t.le_natCast)

/-- Reversal of a concatenated cubical Moore path reverses each factor in opposite order along
`Nat.add_comm n m`. -/
theorem symm_comp (α : MooreCubePath n X a b) (β : MooreCubePath m X b c) :
    MooreCubePath.cast (Nat.add_comm n m) rfl rfl (α.comp β).symm = β.symm.comp α.symm := by
  ext t
  rw [cast_apply, symm_apply]
  generalize hs_def :
    MooreInterval.rev (MooreInterval.castHomeomorph (Nat.add_comm n m).symm t) = s
  have hs : (s : ℝ) = (n : ℝ) + (m : ℝ) - (t : ℝ) := by
    rw [← hs_def, MooreInterval.coe_rev, MooreInterval.coe_castHomeomorph]; push_cast; ring
  rcases le_total (t : ℝ) (m : ℝ) with ht | ht
  · have hge : (n : ℝ) ≤ (s : ℝ) := by linarith
    rw [comp_apply_of_ge α β hge, comp_apply_of_le β.symm α.symm ht, symm_apply]
    congr 1; apply MooreInterval.ext
    rw [MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 hge), MooreInterval.coe_rev,
      MooreInterval.coe_leftProj, min_eq_left ht, hs]; ring
  · have hle : (s : ℝ) ≤ (n : ℝ) := by linarith
    rw [comp_apply_of_le α β hle, comp_apply_of_ge β.symm α.symm ht, symm_apply]
    congr 1; apply MooreInterval.ext
    rw [MooreInterval.coe_leftProj, min_eq_left hle, MooreInterval.coe_rev,
      MooreInterval.coe_rightProj, max_eq_left (sub_nonneg.2 ht), hs]; ring

/-! #### Functorial `map`, Whiskering, and Strict Distributivity -/

/-- Image of a cubical Moore path under a continuous map `f : C(X, Y)`. -/
def map (f : C(X, Y)) (α : MooreCubePath n X a b) : MooreCubePath n Y (f a) (f b) where
  toContinuousMap := f.comp α.toContinuousMap
  source_eq := by simp
  target_eq := by simp

theorem map_def (f : C(X, Y)) (α : MooreCubePath n X a b) (t : MooreInterval n) :
    α.map f t = f (α t) := by rfl

@[simp, grind =] theorem map_apply (f : C(X, Y)) (α : MooreCubePath n X a b) (t : MooreInterval n) :
    α.map f t = f (α t) := by rfl

@[simp, grind =] theorem map_id (α : MooreCubePath n X a b) : α.map (ContinuousMap.id X) = α :=
  ext fun t ↦ by rw [map_apply]; rfl

@[simp, grind =] theorem map_map {W : Type*} [TopologicalSpace W] (g : C(Y, W)) (f : C(X, Y))
    (α : MooreCubePath n X a b) : (α.map f).map g = α.map (g.comp f) :=
  ext fun t ↦ by rw [map_apply, map_apply, map_apply]; rfl

/-- Continuous maps strictly preserve cubical Moore path concatenation on the nose. -/
@[simp, grind =] theorem map_comp (f : C(X, Y)) (α : MooreCubePath n X a b)
    (β : MooreCubePath m X b c) : (α.comp β).map f = (α.map f).comp (β.map f) := by
  ext t; simp only [map_apply, comp_def]; split_ifs <;> rfl

@[fun_prop] theorem continuous_map (f : C(X, Y)) :
    Continuous (map f : MooreCubePath n X a b → MooreCubePath n Y (f a) (f b)) := by
  refine continuous_iff.2 ?_; simp only [map_apply]; fun_prop

/-- Left whiskering `λ i. μ a (α i) : Path_n X (μ a b) (μ a c)` of a cubical Moore path by a
jointly continuous binary operation `μ : X → X → X`. -/
def whiskerLeft (μ : X → X → X) (hμ : Continuous (Function.uncurry μ)) (a : X)
    (α : MooreCubePath n X b c) : MooreCubePath n X (μ a b) (μ a c) where
  toContinuousMap := ⟨fun t ↦ μ a (α t), by
    change Continuous fun t : MooreInterval n ↦ Function.uncurry μ (a, α t)
    exact hμ.comp (continuous_const.prodMk (map_continuous α))⟩
  source_eq := congrArg (μ a) α.apply_zero
  target_eq := congrArg (μ a) α.apply_last

theorem whiskerLeft_def (μ : X → X → X) (hμ : Continuous (Function.uncurry μ)) (a : X)
    (α : MooreCubePath n X b c) (t : MooreInterval n) :
    whiskerLeft μ hμ a α t = μ a (α t) := by rfl

@[simp, grind =] theorem whiskerLeft_apply (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (a : X) (α : MooreCubePath n X b c) (t : MooreInterval n) :
    whiskerLeft μ hμ a α t = μ a (α t) := by rfl

@[fun_prop] theorem continuous_whiskerLeft (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (a : X) : Continuous (whiskerLeft μ hμ a :
      MooreCubePath n X b c → MooreCubePath n X (μ a b) (μ a c)) := by
  refine continuous_iff.2 ?_
  change Continuous fun p : MooreCubePath n X b c × MooreInterval n ↦
    Function.uncurry μ (a, p.1 p.2)
  exact hμ.comp (continuous_const.prodMk continuous_eval)

/-- Left whiskering distributes strictly (with exact equality and zero casts) over cubical Moore
path concatenation: `(λ i. μ a ((α · β) i)) = (λ i. μ a (α i)) · (λ i. μ a (β i))`. -/
@[simp, grind =] theorem whiskerLeft_comp (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (a : X) (α : MooreCubePath n X b c) (β : MooreCubePath m X c d) :
    whiskerLeft μ hμ a (α.comp β) = (whiskerLeft μ hμ a α).comp (whiskerLeft μ hμ a β) := by
  ext t; simp only [whiskerLeft_apply, comp_def]; split_ifs <;> rfl

/-- Right whiskering `λ i. μ (α i) c : Path_n X (μ a c) (μ b c)` of a cubical Moore path by a
jointly continuous binary operation `μ : X → X → X`. -/
def whiskerRight (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (α : MooreCubePath n X a b) (c : X) : MooreCubePath n X (μ a c) (μ b c) where
  toContinuousMap := ⟨fun t ↦ μ (α t) c, by
    change Continuous fun t : MooreInterval n ↦ Function.uncurry μ (α t, c)
    exact hμ.comp ((map_continuous α).prodMk continuous_const)⟩
  source_eq := congrArg (fun x ↦ μ x c) α.apply_zero
  target_eq := congrArg (fun x ↦ μ x c) α.apply_last

theorem whiskerRight_def (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (α : MooreCubePath n X a b) (c : X) (t : MooreInterval n) :
    whiskerRight μ hμ α c t = μ (α t) c := by rfl

@[simp, grind =] theorem whiskerRight_apply (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (α : MooreCubePath n X a b) (c : X) (t : MooreInterval n) :
    whiskerRight μ hμ α c t = μ (α t) c := by rfl

@[fun_prop] theorem continuous_whiskerRight (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (c : X) : Continuous (fun α : MooreCubePath n X a b ↦ whiskerRight μ hμ α c) := by
  refine continuous_iff.2 ?_
  change Continuous fun p : MooreCubePath n X a b × MooreInterval n ↦
    Function.uncurry μ (p.1 p.2, c)
  exact hμ.comp (continuous_eval.prodMk continuous_const)

/-- Right whiskering distributes strictly (with exact equality and zero casts) over cubical Moore
path concatenation: `(λ i. μ ((α · β) i) d) = (λ i. μ (α i) d) · (λ i. μ (β i) d)`. -/
@[simp, grind =] theorem whiskerRight_comp (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (α : MooreCubePath n X a b) (β : MooreCubePath m X b c) (d : X) :
    whiskerRight μ hμ (α.comp β) d = (whiskerRight μ hμ α d).comp (whiskerRight μ hμ β d) := by
  ext t; simp only [whiskerRight_apply, comp_def]; split_ifs <;> rfl

/-- Left and right whiskering commute with each other when `μ` is strictly associative. -/
theorem whiskerLeft_whiskerRight (μ : X → X → X) (hμ : Continuous (Function.uncurry μ))
    (hassoc : ∀ x y z, μ (μ x y) z = μ x (μ y z)) (a : X) (α : MooreCubePath n X b c) (d : X) :
    MooreCubePath.cast rfl (hassoc a b d).symm (hassoc a c d).symm
      (whiskerLeft μ hμ a (whiskerRight μ hμ α d)) =
      whiskerRight μ hμ (whiskerLeft μ hμ a α) d := by
  ext t
  simp only [cast_apply, whiskerLeft_apply, whiskerRight_apply]
  have ht : MooreInterval.castHomeomorph rfl t = t := by apply MooreInterval.ext; simp
  rw [ht]
  exact (hassoc a (α t) d).symm

end Operations

end MooreCubePath

/-! ### Standing strictly associative multiplication setting -/

/-- Standing topological multiplication hypothesis of Kolomatskaia's setting (Prelude line 351):
a jointly continuous binary multiplication `μ : X → X → X` that is strictly associative on the
nose. -/
class IsStrictlyAssociativeMul (X : Type u) [TopologicalSpace X] (μ : X → X → X) : Prop where
  /-- Joint continuity of `μ` on `X × X`. -/
  continuous_uncurry : Continuous (Function.uncurry μ)
  /-- Strict on-the-nose associativity `μ (μ x y) z = μ x (μ y z)`. -/
  assoc : ∀ x y z : X, μ (μ x y) z = μ x (μ y z)

/-- Every topological semigroup (`Semigroup X` + `ContinuousMul X`) satisfies
`IsStrictlyAssociativeMul X (· * ·)` (for instance `(ℝ, *)` or `TauCeti.MooreLoopSpace Y y`). -/
instance instIsStrictlyAssociativeMulOfSemigroup (X : Type u) [TopologicalSpace X] [Semigroup X]
    [ContinuousMul X] : IsStrictlyAssociativeMul X (· * ·) where
  continuous_uncurry := continuous_mul
  assoc := mul_assoc

/-- Every topological additive semigroup (`AddSemigroup X` + `ContinuousAdd X`) satisfies
`IsStrictlyAssociativeMul X (· + ·)` (for instance `(ℝ, +)`). -/
instance instIsStrictlyAssociativeMulOfAddSemigroup (X : Type u) [TopologicalSpace X]
    [AddSemigroup X] [ContinuousAdd X] : IsStrictlyAssociativeMul X (· + ·) where
  continuous_uncurry := continuous_add
  assoc := add_assoc

end

end Papers.arxiv_2407_10891
