module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredrik Engström, "Generalized quantifiers
   using team semantics", arXiv:2404.17295, https://arxiv.org/abs/2404.17295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula
public import Papers.arxiv_2404_17295.DependenceLogic
public import Papers.arxiv_2404_17295.MtLogic

/-!
# Existential Second-Order Logic and `mt ≤ ESO`

Formalization of existential second-order logic (`esoLang`, `esoLHom`, `esoStructure`,
`ESOFormula`, `ESOSentence`) and the translation `mt ≤ ESO` (`exists_esoFormula_mtModels`,
`exists_esoSentence_mtModels`) from Section 2.1 of Engström's *"Generalized quantifiers using
team semantics"* (`quantifiers_by_teams_arxiv.tex`, lines 493–501).
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w u' v

/-! ## Section 1: Existential Second-Order Logic (`ESOFormula`, `ESOSentence`) -/

@[expose] public section

/-- Language extension `L ∪ {R₀, ..., R_{k-1}}` adding fresh relation symbols of the given
list of arities. -/
def esoLang (L : Language.{u, w}) (arities : List ℕ) : Language.{u, max w 0} where
  Functions := L.Functions
  Relations k := L.Relations k ⊕ { i : Fin arities.length // arities[i] = k }

/-- Canonical language inclusion `L →ᴸ esoLang L arities`. -/
def esoLHom (L : Language.{u, w}) (arities : List ℕ) : L →ᴸ esoLang L arities where
  onFunction {_} f := f
  onRelation {_} R := Sum.inl R

/-- Expansion of an `L`-structure on `M` to `esoLang L arities` by relation interpretations
`Rs`. -/
@[instance_reducible]
def esoStructure (L : Language.{u, w}) (arities : List ℕ) {M : Type v} [L.Structure M]
    (Rs : ∀ i : Fin arities.length, (Fin arities[i] → M) → Prop) :
    (esoLang L arities).Structure M where
  funMap f a := Structure.funMap (L := L) f a
  RelMap := fun
    | Sum.inl R, a => Structure.RelMap R a
    | Sum.inr ⟨i, hi⟩, a => Rs i (a ∘ Fin.cast hi)

/-- Prepending a leading `n`-ary relation interpretation `R` to a tuple `Rs` of relation
interpretations for `as`. -/
def esoConsRel {M : Type v} {n : ℕ} {as : List ℕ} (R : (Fin n → M) → Prop)
    (Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop) :
    ∀ i : Fin (n :: as).length, (Fin (n :: as)[i] → M) → Prop :=
  Fin.cases (motive := fun i : Fin (n :: as).length ↦ (Fin (n :: as)[i] → M) → Prop) R Rs

/-- An existential second-order (`Σ₁¹`) formula over `L` with one free `n`-ary relation
variable `R₀` (index `0`) and existentially quantified relation variables of arities
`arities`. -/
structure ESOFormula (L : Language.{u, w}) (n : ℕ) where
  /-- Arities of the existentially quantified second-order relation variables. -/
  arities : List ℕ
  /-- First-order matrix in the expanded signature `L ∪ {R₀, R₁, ..., R_k}`. -/
  body : (esoLang L (n :: arities)).Sentence

/-- An existential second-order (`Σ₁¹`) sentence over `L`. -/
structure ESOSentence (L : Language.{u, w}) where
  /-- Arities of the existentially quantified second-order relation variables. -/
  arities : List ℕ
  /-- First-order matrix in the expanded signature `L ∪ {R₀, ..., R_{k-1}}`. -/
  body : (esoLang L arities).Sentence

/-- Satisfaction `(M, R) ⊨ Θ` of an `ESOFormula L n` by an `n`-ary relation `R` on `M`. -/
def ESOFormula.Realize {L : Language.{u, w}} (M : Type v) [L.Structure M] {n : ℕ}
    (R : Set (Fin n → M)) (Θ : ESOFormula L n) : Prop :=
  ∃ Rs : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop,
    @Sentence.Realize _ M (esoStructure L (n :: Θ.arities) (esoConsRel (fun a ↦ a ∈ R) Rs))
      Θ.body

/-- Satisfaction `M ⊨ Θ` of an `ESOSentence L`. -/
def ESOSentence.Realize {L : Language.{u, w}} (M : Type v) [L.Structure M]
    (Θ : ESOSentence L) : Prop :=
  ∃ Rs : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop,
    @Sentence.Realize _ M (esoStructure L Θ.arities Rs) Θ.body

end

public section

variable {L : Language.{u, w}} {V : Type u'} {M : Type v}

lemma ESOFormula.realize_def [L.Structure M] {n : ℕ} (R : Set (Fin n → M)) (Θ : ESOFormula L n) :
    Θ.Realize M R =
      ∃ Rs : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop,
        @Sentence.Realize _ M
          (esoStructure L (n :: Θ.arities) (esoConsRel (fun a ↦ a ∈ R) Rs)) Θ.body := rfl

@[simp] lemma ESOFormula.realize_iff [L.Structure M] {n : ℕ} (R : Set (Fin n → M))
    (Θ : ESOFormula L n) :
    Θ.Realize M R ↔
      ∃ Rs : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop,
        @Sentence.Realize _ M
          (esoStructure L (n :: Θ.arities) (esoConsRel (fun a ↦ a ∈ R) Rs)) Θ.body := Iff.rfl

lemma ESOSentence.realize_def [L.Structure M] (Θ : ESOSentence L) :
    Θ.Realize M =
      ∃ Rs : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop,
        @Sentence.Realize _ M (esoStructure L Θ.arities Rs) Θ.body := rfl

@[simp] lemma ESOSentence.realize_iff [L.Structure M] (Θ : ESOSentence L) :
    Θ.Realize M ↔
      ∃ Rs : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop,
        @Sentence.Realize _ M (esoStructure L Θ.arities Rs) Θ.body := Iff.rfl

/-- Atomic relation formula for the `i`-th added relation symbol of `esoLang L as`. -/
@[expose] def esoRelAtom {as : List ℕ} {m k : ℕ} (i : Fin as.length) (hi : as[i] = m)
    (ts : Fin m → (esoLang L as).Term (Empty ⊕ Fin k)) :
    (esoLang L as).BoundedFormula Empty k :=
  Relations.boundedFormula (Sum.inr ⟨i, hi⟩) ts

/-- Variable-tuple term vector `fun i ↦ Term.var (Sum.inr (k i))`. -/
@[expose] def esoVarTuple {as : List ℕ} {m : ℕ} (k : Fin m → Fin m) :
    Fin m → (esoLang L as).Term (Empty ⊕ Fin m) := fun i ↦ Term.var (Sum.inr (k i))

@[simp] lemma esoConsRel_zero {n : ℕ} {as : List ℕ} (R : (Fin n → M) → Prop)
    (Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop) : esoConsRel R Rs 0 = R := rfl

@[simp] lemma esoConsRel_succ {n : ℕ} {as : List ℕ} (R : (Fin n → M) → Prop)
    (Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop) (i : Fin as.length) :
    esoConsRel R Rs i.succ = Rs i := rfl

@[simp] lemma realize_esoRelAtom [L.Structure M] {as : List ℕ} {m k : ℕ}
    (Rs : ∀ j : Fin as.length, (Fin as[j] → M) → Prop) (i : Fin as.length) (hi : as[i] = m)
    (ts : Fin m → (esoLang L as).Term (Empty ⊕ Fin k)) (a : Fin k → M) :
    @BoundedFormula.Realize _ M (esoStructure L as Rs) _ _
        (esoRelAtom i hi ts) Empty.elim a ↔
      Rs i (fun j ↦ @Term.realize _ M (esoStructure L as Rs) _
        (Sum.elim Empty.elim a) (ts (j.cast hi))) := Iff.rfl

lemma eso_realize_alls [L.Structure M] {as : List ℕ}
    (Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop) {m : ℕ}
    (φ : (esoLang L as).BoundedFormula Empty m) :
    @Sentence.Realize _ M (esoStructure L as Rs) φ.alls ↔
      ∀ a : Fin m → M,
        @BoundedFormula.Realize _ M (esoStructure L as Rs) _ _ φ Empty.elim a := by
  let S := esoStructure L as Rs
  exact (@BoundedFormula.realize_alls _ M S Empty m φ default).trans (forall_congr' fun a ↦
    iff_of_eq (congrArg (fun f ↦ @BoundedFormula.Realize _ M S _ _ φ f a)
      (Subsingleton.elim default Empty.elim)))

lemma some_toTotal_of_mem_dom [Nonempty M] {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) {v : V} (hv : v ∈ d) : some (toTotal s v) = s v := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hs v).mpr hv); simp [toTotal_apply, ha]

/-! ## Section 2: Translation `mt ≤ ESO` (Proposition L493–498) -/

section MtToESO

private lemma comp_finCast_eq_iff {k : ℕ} (h : k = k) (P : (Fin k → M) → Prop) (a : Fin k → M) :
    P (a ∘ Fin.cast h) ↔ P a :=
  iff_of_eq (congrArg P (funext fun _ ↦ rfl))

private def esoEmbed (L : Language.{u, w}) {as₁ as₂ : List ℕ}
    (f : Fin as₁.length → Fin as₂.length) (hf : ∀ i, as₁[i] = as₂[f i]) :
    esoLang L as₁ →ᴸ esoLang L as₂ where
  onFunction {_} g := g
  onRelation {_}
    | Sum.inl R => Sum.inl R
    | Sum.inr ⟨i, hi⟩ => Sum.inr ⟨f i, (hf i).symm.trans hi⟩

private lemma realize_esoEmbed_cons [L.Structure M] {n m : ℕ} {as₁ as₂ : List ℕ}
    (f : Fin (n :: as₁).length → Fin (m :: as₂).length)
    (hf : ∀ i, (n :: as₁)[i] = (m :: as₂)[f i])
    (Rs₂ : ∀ j : Fin (m :: as₂).length, (Fin (m :: as₂)[j] → M) → Prop)
    (R₁ : (Fin n → M) → Prop) (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (h0 : ∀ a, Rs₂ (f 0) (a ∘ Fin.cast (hf 0).symm) ↔ R₁ a)
    (hs : ∀ (i : Fin as₁.length) (a : Fin as₁[i] → M),
      Rs₂ (f i.succ) (a ∘ Fin.cast (hf i.succ).symm) ↔ Rs₁ i a)
    (φ : (esoLang L (n :: as₁)).Sentence) :
    @Sentence.Realize _ M (esoStructure L (m :: as₂) Rs₂) ((esoEmbed L f hf).onSentence φ) ↔
      @Sentence.Realize _ M (esoStructure L (n :: as₁) (esoConsRel R₁ Rs₁)) φ := by
  let S₂ := esoStructure L (m :: as₂) Rs₂
  let S₁ := esoStructure L (n :: as₁) (fun i a ↦ Rs₂ (f i) (a ∘ Fin.cast (hf i).symm))
  have hexp : @LHom.IsExpansionOn _ _ (esoEmbed L f hf) M S₁ S₂ :=
    { map_onFunction := fun _ _ ↦ rfl
      map_onRelation := fun | Sum.inl _, _ => rfl | Sum.inr ⟨_, _⟩, _ => rfl }
  have heq : (fun i a ↦ Rs₂ (f i) (a ∘ Fin.cast (hf i).symm)) = esoConsRel R₁ Rs₁ := by
    funext i a; cases i using Fin.cases with
    | zero => exact propext (h0 a)
    | succ i => exact propext (hs i a)
  rw [show esoStructure L (n :: as₁) (esoConsRel R₁ Rs₁) = S₁ from heq ▸ rfl]
  exact @LHom.realize_onSentence _ _ M S₁ S₂ (esoEmbed L f hf) hexp φ

private lemma realize_esoLHom_boundedFormula [L.Structure M] {as : List ℕ}
    (Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop) {m : ℕ}
    (φ : L.BoundedFormula Empty m) (a : Fin m → M) :
    @BoundedFormula.Realize _ M (esoStructure L as Rs) _ _
        ((esoLHom L as).onBoundedFormula φ) Empty.elim a ↔
      φ.Realize Empty.elim a := by
  let S := esoStructure L as Rs
  have hexp : @LHom.IsExpansionOn _ _ (esoLHom L as) M _ S :=
    { map_onFunction := fun _ _ ↦ rfl, map_onRelation := fun _ _ ↦ rfl }
  exact @LHom.realize_onBoundedFormula _ _ M _ _ S (esoLHom L as) hexp _ φ Empty.elim a

private lemma realize_esoRelAtom0_sentence [L.Structure M] {as : List ℕ}
    (Rs : ∀ j : Fin (0 :: as).length, (Fin (0 :: as)[j] → M) → Prop) :
    @Sentence.Realize _ M (esoStructure L (0 :: as) Rs) (esoRelAtom 0 rfl Fin.elim0) ↔
      Rs 0 Fin.elim0 := by
  let S := esoStructure L (0 :: as) Rs
  have h1 : @BoundedFormula.Realize _ M S Empty 0 (esoRelAtom 0 rfl Fin.elim0) default default =
      @BoundedFormula.Realize _ M S Empty 0 (esoRelAtom 0 rfl Fin.elim0) Empty.elim default := by
    rw [Subsingleton.elim (default : Empty → M) Empty.elim]
  have hfn : (fun j : Fin ((0 :: as)[0]) ↦ @Term.realize _ M S (Empty ⊕ Fin 0)
      (Sum.elim Empty.elim default) (Fin.elim0 (j.cast rfl))) = Fin.elim0 :=
    funext fun ⟨k, hk⟩ ↦ absurd hk (Nat.not_lt_zero k)
  exact (iff_of_eq h1).trans ((realize_esoRelAtom Rs 0 rfl Fin.elim0 default).trans
    (iff_of_eq (congrArg (Rs 0) hfn)))

private lemma eso_realize_inf [L.Structure M] {as : List ℕ}
    (Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop) (φ ψ : (esoLang L as).Sentence) :
    @Sentence.Realize _ M (esoStructure L as Rs) (φ ⊓ ψ) ↔
      @Sentence.Realize _ M (esoStructure L as Rs) φ ∧
      @Sentence.Realize _ M (esoStructure L as Rs) ψ := by
  let S := esoStructure L as Rs; exact @Sentence.realize_inf _ M S φ ψ

private lemma eso_realize_sup [L.Structure M] {as : List ℕ}
    (Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop) (φ ψ : (esoLang L as).Sentence) :
    @Sentence.Realize _ M (esoStructure L as Rs) (φ ⊔ ψ) ↔
      @Sentence.Realize _ M (esoStructure L as Rs) φ ∨
      @Sentence.Realize _ M (esoStructure L as Rs) ψ := by
  let S := esoStructure L as Rs; exact @Sentence.realize_sup _ M S φ ψ

private def esoAppendRel {as₁ as₂ : List ℕ}
    (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (Rs₂ : ∀ j : Fin as₂.length, (Fin as₂[j] → M) → Prop) :
    ∀ k : Fin (as₁ ++ as₂).length, (Fin (as₁ ++ as₂)[k] → M) → Prop := fun k a ↦
  if h : k.val < as₁.length then
    Rs₁ ⟨k.val, h⟩ (a ∘ Fin.cast (List.getElem_append_left h).symm)
  else
    have hk : k.val - as₁.length < as₂.length := by
      have hlen : k.val < as₁.length + as₂.length := by simpa using k.isLt
      omega
    Rs₂ ⟨k.val - as₁.length, hk⟩
      (a ∘ Fin.cast (List.getElem_append_right (Nat.le_of_not_lt h)).symm)

private def finLeft {as₁ as₂ : List ℕ} (i : Fin as₁.length) : Fin (as₁ ++ as₂).length :=
  ⟨i.val, by simp [Nat.lt_add_right _ i.isLt]⟩

private def finRight {as₁ as₂ : List ℕ} (j : Fin as₂.length) : Fin (as₁ ++ as₂).length :=
  ⟨as₁.length + j.val, by simp [Nat.add_lt_add_left j.isLt]⟩

private lemma getElem_finLeft {as₁ as₂ : List ℕ} (i : Fin as₁.length) :
    as₁[i] = (as₁ ++ as₂)[finLeft (as₂ := as₂) i] := (List.getElem_append_left i.isLt).symm

private lemma getElem_finRight {as₁ as₂ : List ℕ} (j : Fin as₂.length) :
    as₂[j] = (as₁ ++ as₂)[finRight (as₁ := as₁) j] := by
  simp [finRight, List.getElem_append_right (Nat.le_add_right as₁.length j.val)]

@[simp] private lemma esoAppendRel_left {as₁ as₂ : List ℕ}
    (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (Rs₂ : ∀ j : Fin as₂.length, (Fin as₂[j] → M) → Prop) (i : Fin as₁.length)
    (a : Fin as₁[i] → M) :
    esoAppendRel Rs₁ Rs₂ (finLeft i) (a ∘ Fin.cast (getElem_finLeft i).symm) = Rs₁ i a := by
  simp only [esoAppendRel, finLeft, i.isLt, ↓reduceDIte]; rfl

@[simp] private lemma esoAppendRel_right {as₁ as₂ : List ℕ}
    (Rs₁ : ∀ i : Fin as₁.length, (Fin as₁[i] → M) → Prop)
    (Rs₂ : ∀ j : Fin as₂.length, (Fin as₂[j] → M) → Prop) (j : Fin as₂.length)
    (a : Fin as₂[j] → M) :
    esoAppendRel Rs₁ Rs₂ (finRight j) (a ∘ Fin.cast (getElem_finRight j).symm) = Rs₂ j a := by
  have hnot : ¬ (as₁.length + j.val < as₁.length) := by omega
  simp only [esoAppendRel, finRight, hnot, ↓reduceDIte]
  have hfn : ∀ (k : Fin as₂.length) (_ : k = j)
      (h1 : as₂[k] = (as₁ ++ as₂)[as₁.length + j.val])
      (h2 : (as₁ ++ as₂)[as₁.length + j.val] = as₂[j]),
      Rs₂ k ((a ∘ Fin.cast h2) ∘ Fin.cast h1) = Rs₂ j a := by rintro _ rfl _ _; rfl
  exact hfn _ (Fin.ext (Nat.add_sub_cancel_left _ _)) _ _

private noncomputable def assignOfTuple {n : ℕ} (xs : Fin n → V) (a : Fin n → M) : V → Option M :=
  fun v ↦ let _ := Classical.dec (∃ i : Fin n, xs i = v)
    if h : ∃ i : Fin n, xs i = v then some (a h.choose) else none

private lemma assignOfTuple_of_notMem {n : ℕ} {xs : Fin n → V} (a : Fin n → M) {v : V}
    (hv : ∀ i, xs i ≠ v) : assignOfTuple xs a v = none := by
  classical
  have h : ¬ ∃ i : Fin n, xs i = v := fun ⟨i, hi⟩ ↦ hv i hi
  simp only [assignOfTuple, h, ↓reduceDIte]

private lemma assignOfTuple_apply {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs)
    (a : Fin n → M) (i : Fin n) : assignOfTuple xs a (xs i) = some (a i) := by
  classical
  have h : ∃ k : Fin n, xs k = xs i := ⟨i, rfl⟩
  simp only [assignOfTuple, h, ↓reduceDIte]; rw [hxs h.choose_spec]

private lemma hasDom_assignOfTuple [DecidableEq V] {n : ℕ} (xs : Fin n → V) (a : Fin n → M) :
    HasDom (assignOfTuple xs a) (Finset.univ.image xs) := fun v ↦ by
  classical
  simp only [assignOfTuple, Finset.mem_image, Finset.mem_univ, true_and]
  split_ifs with h <;> simp [h]

private lemma assignOfTuple_eq_of_eq [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {s : V → Option M} (hs : HasDom s (Finset.univ.image xs))
    {a : Fin n → M} (ha : ∀ i, s (xs i) = some (a i)) : assignOfTuple xs a = s := by
  funext v; by_cases hv : v ∈ Finset.univ.image xs
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv; rw [assignOfTuple_apply hxs, ha i]
  · rw [assignOfTuple_of_notMem _ fun i hi ↦ hv (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)]
    exact (Option.not_isSome_iff_eq_none.mp (mt (hs v).mp hv)).symm

private lemma eq_assignOfTuple [DecidableEq V] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {s : V → Option M} (hs : HasDom s (Finset.univ.image xs)) :
    s = assignOfTuple xs (fun i ↦ toTotal s (xs i)) :=
  (assignOfTuple_eq_of_eq hxs hs fun i ↦
    (some_toTotal_of_mem_dom hs (Finset.mem_image_of_mem xs (Finset.mem_univ i))).symm).symm

private lemma mem_relOf_iff_assignOfTuple [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {X : DomTeam V M} (hdom : X.dom = Finset.univ.image xs)
    (a : Fin n → M) : a ∈ X.relOf xs ↔ assignOfTuple xs a ∈ X :=
  ⟨fun ⟨_, hs, hsa⟩ ↦ assignOfTuple_eq_of_eq hxs (hdom ▸ X.mem_dom _ hs) hsa ▸ hs,
    fun hmem ↦ ⟨assignOfTuple xs a, hmem, assignOfTuple_apply hxs a⟩⟩

private def teamOfRel [DecidableEq V] {n : ℕ} (xs : Fin n → V) (R : (Fin n → M) → Prop) :
    DomTeam V M where
  dom := Finset.univ.image xs
  carrier := { s | HasDom s (Finset.univ.image xs) ∧ ∃ a, R a ∧ ∀ i, s (xs i) = some (a i) }
  mem_dom _ hs := hs.1

private lemma relOf_teamOfRel [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (R : (Fin n → M) → Prop) :
    (teamOfRel xs R).relOf xs = { a | R a } := by
  ext a; exact ⟨fun ⟨_, ⟨_, b, hb, hsb⟩, hsa⟩ ↦
      (funext fun i ↦ Option.some.inj ((hsa i).symm.trans (hsb i))) ▸ hb,
    fun ha ↦ ⟨assignOfTuple xs a, ⟨hasDom_assignOfTuple xs a, a, ha, assignOfTuple_apply hxs a⟩,
      assignOfTuple_apply hxs a⟩⟩

private lemma snoc_injective [DecidableEq V] {n : ℕ} {xs : Fin n → V} {x : V}
    (hxs : Function.Injective xs) (hx : x ∉ Finset.univ.image xs) :
    Function.Injective (Fin.snoc xs x : Fin (n + 1) → V) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' hj ↦ ?_) j
  · exact fun _ ↦ rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hj
    exact False.elim (hx (Finset.mem_image.mpr ⟨j', Finset.mem_univ _, hj.symm⟩))
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact fun hj ↦ False.elim (hx (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hj⟩))
  · simp only [Fin.snoc_castSucc] at hj; exact congrArg Fin.castSucc (hxs hj)

private lemma image_snoc [DecidableEq V] {n : ℕ} (xs : Fin n → V) (x : V) :
    Finset.univ.image (Fin.snoc xs x : Fin (n + 1) → V) = insert x (Finset.univ.image xs) := by
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.lastCases (Or.inl (by simp)) (fun i' ↦ Or.inr ⟨i', by simp⟩) i,
    fun h ↦ h.elim (fun hv ↦ ⟨Fin.last n, by simp [hv]⟩) fun ⟨i, hi⟩ ↦ ⟨i.castSucc, by simp [hi]⟩⟩

private lemma assignOfTuple_update [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (a : Fin n → M) (j : Fin n) (b : M) :
    Function.update (assignOfTuple xs a) (xs j) (some b) =
      assignOfTuple xs (Function.update a j b) := by
  refine (assignOfTuple_eq_of_eq hxs (fun v ↦ ?_) fun i ↦ ?_).symm
  · by_cases hv : v = xs j
    · subst hv; simp [Finset.mem_image_of_mem xs (Finset.mem_univ j)]
    · simp [hv, hasDom_assignOfTuple xs a v]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [Function.update_of_ne (fun h ↦ hij (hxs h)), Function.update_of_ne hij,
        assignOfTuple_apply hxs]

private lemma assignOfTuple_snoc [DecidableEq V] {n : ℕ} {xs : Fin n → V} {x : V}
    (hxs : Function.Injective xs) (hx : x ∉ Finset.univ.image xs) (a : Fin n → M) (b : M) :
    Function.update (assignOfTuple xs a) x (some b) =
      assignOfTuple (Fin.snoc xs x) (Fin.snoc a b) := by
  refine (assignOfTuple_eq_of_eq (snoc_injective hxs hx) (fun v ↦ ?_) fun i ↦ ?_).symm
  · rw [image_snoc]; by_cases hv : v = x <;> simp [hv, hasDom_assignOfTuple xs a v]
  · refine Fin.lastCases (by simp [Fin.snoc_last]) (fun i' ↦ ?_) i
    have hne : xs i' ≠ x := fun h ↦ hx (h ▸ Finset.mem_image_of_mem xs (Finset.mem_univ i'))
    simp [Fin.snoc_castSucc, Function.update_of_ne hne, assignOfTuple_apply hxs]

private lemma choose_var_spec [DecidableEq V] {n : ℕ} {xs : Fin n → V} {v : V}
    (hv : (Term.var v : L.Term V).varFinset ⊆ Finset.univ.image xs) : ∃ i : Fin n, xs i = v :=
  let ⟨i, _, hi⟩ := Finset.mem_image.mp (hv (by simp [Term.varFinset])); ⟨i, hi⟩

private noncomputable def termToFin [DecidableEq V] {n : ℕ} (xs : Fin n → V) :
    (t : L.Term V) → t.varFinset ⊆ Finset.univ.image xs → L.Term (Empty ⊕ Fin n)
  | .var v, hv => .var (Sum.inr (choose_var_spec (L := L) hv).choose)
  | .func f ts, hv => .func f fun k ↦ termToFin xs (ts k) fun v hvk ↦ hv (by
      simp only [Term.varFinset, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨k, hvk⟩)

private lemma realize_termToFin [DecidableEq V] [L.Structure M] [Nonempty M] {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (a : Fin n → M) (t : L.Term V)
    (ht : t.varFinset ⊆ Finset.univ.image xs) :
    (termToFin xs t ht).realize (Sum.elim Empty.elim a) =
      t.realize (toTotal (assignOfTuple xs a)) := by
  induction t with
  | var v =>
    have hv := (choose_var_spec (L := L) ht).choose_spec
    simp only [termToFin, Term.realize_var, Sum.elim_inr]
    conv_rhs => rw [← hv]
    exact (toTotal_apply_eq_of_eq_some (assignOfTuple_apply hxs a _)).symm
  | func f ts ih => simp only [termToFin, Term.realize_func]; congr 1; funext k; exact ih k _

private lemma rel_varFinset_subset [DecidableEq V] {k n : ℕ} {R : L.Relations k}
    {ts : Fin k → L.Term V} {xs : Fin n → V}
    (h : (Atom.rel R ts).fv ⊆ Finset.univ.image xs) (i : Fin k) :
    (ts i).varFinset ⊆ Finset.univ.image xs := fun v hv ↦ h (by
  change v ∈ Finset.univ.biUnion fun j ↦ (ts j).varFinset
  exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩)

private noncomputable def litToBF [DecidableEq V] {n : ℕ} (xs : Fin n → V)
    (ℓ : Literal L V) (hℓ : ℓ.fv ⊆ Finset.univ.image xs) : L.BoundedFormula Empty n :=
  let atomToBF (at' : Atom L V) (hat : at'.fv ⊆ Finset.univ.image xs) :
      L.BoundedFormula Empty n :=
    match at', hat with
    | .eq t₁ t₂, h =>
        (termToFin xs t₁ (Finset.Subset.trans Finset.subset_union_left h)).bdEqual
          (termToFin xs t₂ (Finset.Subset.trans Finset.subset_union_right h))
    | .rel R ts, h =>
        Relations.boundedFormula R fun k ↦ termToFin xs (ts k) (rel_varFinset_subset h k)
  match ℓ, hℓ with
  | .pos at', h => atomToBF at' h
  | .neg at', h => ∼(atomToBF at' h)

private lemma realize_litToBF [DecidableEq V] [L.Structure M] [Nonempty M] {n : ℕ}
    {xs : Fin n → V} (hxs : Function.Injective xs) (a : Fin n → M) (ℓ : Literal L V)
    (hℓ : ℓ.fv ⊆ Finset.univ.image xs) :
    (litToBF xs ℓ hℓ).Realize Empty.elim a ↔ ℓ.Realize (toTotal (assignOfTuple xs a)) := by
  cases ℓ with
  | pos at' => cases at' <;> simp [litToBF, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel, realize_termToFin hxs]
  | neg at' => cases at' <;> simp [litToBF, BoundedFormula.realize_bdEqual,
      BoundedFormula.realize_rel, realize_termToFin hxs]

private lemma update_restrict_assignOfTuple [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (a : Fin n → M) (j : Fin n) (b : M) :
    Function.update
        (restrictAssign (assignOfTuple xs a) ((Finset.univ.image xs).erase (xs j)))
        (xs j) (some b) = assignOfTuple xs (Function.update a j b) := by
  rw [← assignOfTuple_update hxs]; funext v; by_cases hv : v = xs j
  · subst hv; simp
  · by_cases hvm : v ∈ Finset.univ.image xs
    · simp [hv, hvm]
    · simp [hv, hvm, assignOfTuple_of_notMem _
        fun i hi ↦ hvm (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)]

private lemma bool_quant_congr {α : Type*} {b : Bool} {P Q : α → Prop} (h : ∀ x, P x ↔ Q x) :
    (if b then ∀ x, P x else ∃ x, P x) ↔ (if b then ∀ x, Q x else ∃ x, Q x) := by
  cases b <;> simp [h]

private lemma mem_teamQuant_iff_of_mem [DecidableEq V] (isAll : Bool) {x : V} {Z : DomTeam V M}
    (hxZ : x ∈ Z.dom) (s : V → Option M) :
    s ∈ (if isAll then Z.teamAll x else Z.teamEx x) ↔
      HasDom s (Z.dom.erase x) ∧
        (if isAll then ∀ b : M, Function.update s x (some b) ∈ Z
         else ∃ b : M, Function.update s x (some b) ∈ Z) := by
  cases isAll <;> simp [DomTeam.mem_teamEx_iff_of_mem hxZ, DomTeam.mem_teamAll_iff_of_mem hxZ]

private lemma quant_eq_iff_relOf_mem [DecidableEq V] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) {X Y : DomTeam V M} (hX : X.dom = Finset.univ.image xs)
    (hY : Y.dom = Finset.univ.image xs) (j : Fin n) (isAll : Bool) :
    (if isAll then Y.teamAll (xs j) else Y.teamEx (xs j)) = X.teamEx (xs j) ↔
      ∀ a : Fin n → M,
        (if isAll then ∀ b : M, Function.update a j b ∈ Y.relOf xs
         else ∃ b : M, Function.update a j b ∈ Y.relOf xs) ↔
          (∃ b : M, Function.update a j b ∈ X.relOf xs) := by
  have hxX : xs j ∈ X.dom := hX ▸ Finset.mem_image_of_mem xs (Finset.mem_univ j)
  have hxY : xs j ∈ Y.dom := hY ▸ Finset.mem_image_of_mem xs (Finset.mem_univ j)
  have hdom_op : ∀ Z : DomTeam V M, (if isAll then Z.teamAll (xs j) else Z.teamEx (xs j)).dom =
      Z.dom.erase (xs j) := fun Z ↦ by cases isAll <;> simp
  constructor
  · intro h a
    let s := restrictAssign (assignOfTuple xs a) ((Finset.univ.image xs).erase (xs j))
    have hmem := iff_of_eq (congrArg (fun T ↦ s ∈ T) h)
    have hds : HasDom s ((Finset.univ.image xs).erase (xs j)) := by
      have hsub := Finset.inter_eq_right.mpr (Finset.erase_subset (xs j) (Finset.univ.image xs))
      rw [← hsub]
      exact hasDom_restrictAssign
        (hasDom_assignOfTuple xs a) ((Finset.univ.image xs).erase (xs j))
    rw [mem_teamQuant_iff_of_mem isAll hxY, DomTeam.mem_teamEx_iff_of_mem hxX, hX, hY] at hmem
    have hmem' :
        (if isAll then ∀ b : M, Function.update s (xs j) (some b) ∈ Y
         else ∃ b : M, Function.update s (xs j) (some b) ∈ Y) ↔
          ∃ b : M, Function.update s (xs j) (some b) ∈ X :=
      ⟨fun hb ↦ (hmem.mp ⟨hds, hb⟩).2, fun hb ↦ (hmem.mpr ⟨hds, hb⟩).2⟩
    simpa [s, update_restrict_assignOfTuple hxs, ← mem_relOf_iff_assignOfTuple hxs hY,
      ← mem_relOf_iff_assignOfTuple hxs hX] using hmem'
  · intro h
    refine DomTeam.ext (by simp [hdom_op, hX, hY]) fun s ↦ ?_
    rw [mem_teamQuant_iff_of_mem isAll hxY, DomTeam.mem_teamEx_iff_of_mem hxX, hX, hY]
    refine and_congr_right fun hds ↦ ?_
    let s' := Function.update s (xs j) (some (Classical.arbitrary M))
    have hds' : HasDom s' (Finset.univ.image xs) := fun v ↦ by
      by_cases hv : v = xs j <;> simp [s', hv, hds v, Finset.mem_erase]
    have hupd : ∀ b : M, Function.update s (xs j) (some b) =
        assignOfTuple xs (Function.update (fun i ↦ toTotal s' (xs i)) j b) := fun b ↦ by
      rw [← assignOfTuple_update hxs, ← eq_assignOfTuple hxs hds']
      funext v; by_cases hv : v = xs j <;> simp [s', hv]
    refine (bool_quant_congr fun b ↦ by
      rw [hupd b, ← mem_relOf_iff_assignOfTuple hxs hY]).trans
        ((h _).trans (exists_congr fun b ↦ by
          rw [hupd b, ← mem_relOf_iff_assignOfTuple hxs hX]))

private lemma quant_eq_iff_relOf_notMem [DecidableEq V] [Nonempty M] {n : ℕ} {xs : Fin n → V}
    {x : V} (hxs : Function.Injective xs) (hx : x ∉ Finset.univ.image xs)
    {X Y : DomTeam V M} (hX : X.dom = Finset.univ.image xs)
    (hY : Y.dom = Finset.univ.image (Fin.snoc xs x)) (isAll : Bool) :
    (if isAll then Y.teamAll x else Y.teamEx x) = X.teamEx x ↔
      ∀ a : Fin n → M,
        (if isAll then ∀ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)
         else ∃ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)) ↔ a ∈ X.relOf xs := by
  have hxX : x ∉ X.dom := hX ▸ hx
  have hxY : x ∈ Y.dom := by rw [hY, image_snoc]; exact Finset.mem_insert_self x _
  have hYerase : Y.dom.erase x = Finset.univ.image xs := by
    rw [hY, image_snoc, Finset.erase_insert hx]
  have hsnoc := snoc_injective hxs hx
  have hdom_op : (if isAll then Y.teamAll x else Y.teamEx x).dom = Y.dom.erase x := by
    cases isAll <;> simp
  have hP : ∀ a : Fin n → M,
      (if isAll then ∀ b : M, Function.update (assignOfTuple xs a) x (some b) ∈ Y
       else ∃ b : M, Function.update (assignOfTuple xs a) x (some b) ∈ Y) ↔
      (if isAll then ∀ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)
       else ∃ b : M, Fin.snoc a b ∈ Y.relOf (Fin.snoc xs x)) := fun a ↦
    bool_quant_congr fun b ↦ by
      rw [assignOfTuple_snoc hxs hx, ← mem_relOf_iff_assignOfTuple hsnoc hY]
  rw [DomTeam.teamEx_of_notMem hxX]
  constructor
  · intro h a
    have hmem := iff_of_eq (congrArg (fun T ↦ assignOfTuple xs a ∈ T) h)
    rw [mem_teamQuant_iff_of_mem isAll hxY, hYerase] at hmem
    simp only [hasDom_assignOfTuple xs a, true_and, hP a,
      ← mem_relOf_iff_assignOfTuple hxs hX] at hmem
    exact hmem
  · intro h
    refine DomTeam.ext (by simp [hdom_op, hYerase, hX]) fun s ↦ ?_
    rw [mem_teamQuant_iff_of_mem isAll hxY, hYerase]
    refine ⟨fun ⟨hds, hb⟩ ↦ ?_, fun hs ↦ ?_⟩
    · have hseq := eq_assignOfTuple hxs hds; rw [hseq] at hb ⊢
      exact (mem_relOf_iff_assignOfTuple hxs hX _).mp ((h _).mp ((hP _).mp hb))
    · have hds : HasDom s (Finset.univ.image xs) := hX ▸ X.mem_dom s hs
      have hseq := eq_assignOfTuple hxs hds; rw [hseq] at hs
      refine ⟨hds, ?_⟩; rw [hseq]
      exact (hP _).mpr ((h _).mpr ((mem_relOf_iff_assignOfTuple hxs hX _).mpr hs))

private def esoBinIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₁).length → Fin (n :: n :: n :: (as₁ ++ as₂)).length :=
  Fin.cases 1 fun i ↦ (finLeft i).succ.succ.succ

private def esoBinIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₂).length → Fin (n :: n :: n :: (as₁ ++ as₂)).length :=
  Fin.cases 2 fun j ↦ (finRight j).succ.succ.succ

private lemma getElem_esoBinIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) (i : Fin (n :: as₁).length) :
    (n :: as₁)[i] = (n :: n :: n :: (as₁ ++ as₂))[esoBinIdx₁ as₁ as₂ i] :=
  Fin.cases rfl (fun k ↦ getElem_finLeft k) i

private lemma getElem_esoBinIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) (j : Fin (n :: as₂).length) :
    (n :: as₂)[j] = (n :: n :: n :: (as₁ ++ as₂))[esoBinIdx₂ as₁ as₂ j] :=
  Fin.cases rfl (fun k ↦ getElem_finRight k) j

private def esoBinOp (isAnd : Bool) {n : ℕ} (Θ₁ Θ₂ : ESOFormula L n) : ESOFormula L n :=
  let as := n :: n :: (Θ₁.arities ++ Θ₂.arities)
  let r0 := esoRelAtom (L := L) (as := n :: as) 0 rfl (esoVarTuple id)
  let r1 := esoRelAtom (L := L) (as := n :: as) 1 rfl (esoVarTuple id)
  let r2 := esoRelAtom (L := L) (as := n :: as) 2 rfl (esoVarTuple id)
  { arities := as
    body := (r0.iff (if isAnd then r1 ⊓ r2 else r1 ⊔ r2)).alls ⊓
      (esoEmbed L (esoBinIdx₁ _ _) (getElem_esoBinIdx₁ _ _)).onSentence Θ₁.body ⊓
      (esoEmbed L (esoBinIdx₂ _ _) (getElem_esoBinIdx₂ _ _)).onSentence Θ₂.body }

private lemma realize_esoBinOp [L.Structure M] (isAnd : Bool) {n : ℕ}
    (Θ₁ Θ₂ : ESOFormula L n) (R : Set (Fin n → M)) :
    (esoBinOp isAnd Θ₁ Θ₂).Realize M R ↔
      ∃ R₁ R₂ : Set (Fin n → M),
        (∀ a : Fin n → M, a ∈ R ↔ if isAnd then a ∈ R₁ ∧ a ∈ R₂ else a ∈ R₁ ∨ a ∈ R₂) ∧
          Θ₁.Realize M R₁ ∧ Θ₂.Realize M R₂ := by
  let as := n :: n :: (Θ₁.arities ++ Θ₂.arities)
  let f₁ := esoBinIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let f₂ := esoBinIdx₂ (n := n) Θ₁.arities Θ₂.arities
  let hf₁ := getElem_esoBinIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let hf₂ := getElem_esoBinIdx₂ (n := n) Θ₁.arities Θ₂.arities
  let r0 := esoRelAtom (L := L) (as := n :: as) 0 rfl (esoVarTuple id)
  let r1 := esoRelAtom (L := L) (as := n :: as) 1 rfl (esoVarTuple id)
  let r2 := esoRelAtom (L := L) (as := n :: as) 2 rfl (esoVarTuple id)
  constructor
  · rintro ⟨Rs, hbody⟩
    change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
      ((r0.iff (if isAnd then r1 ⊓ r2 else r1 ⊔ r2)).alls ⊓
        (esoEmbed L f₁ hf₁).onSentence Θ₁.body ⊓
        (esoEmbed L f₂ hf₂).onSentence Θ₂.body) at hbody
    obtain ⟨h01, h2⟩ := (eso_realize_inf _ _ _).mp hbody
    obtain ⟨hlink, h1⟩ := (eso_realize_inf _ _ _).mp h01
    let idx0 : Fin as.length := ⟨0, Nat.zero_lt_succ _⟩
    let idx1 : Fin as.length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩
    let R₁ : Set (Fin n → M) := { a | Rs idx0 a }
    let R₂ : Set (Fin n → M) := { a | Rs idx1 a }
    refine ⟨R₁, R₂, fun a ↦ ?_,
      ⟨fun i a ↦ Rs (finLeft i).succ.succ (a ∘ Fin.cast (getElem_finLeft i).symm),
        (realize_esoEmbed_cons f₁ hf₁ _ _ _
          (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R₁) a)
          (fun _ _ ↦ Iff.rfl) Θ₁.body).mp h1⟩,
      ⟨fun j a ↦ Rs (finRight j).succ.succ (a ∘ Fin.cast (getElem_finRight j).symm),
        (realize_esoEmbed_cons f₂ hf₂ _ _ _
          (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R₂) a)
          (fun _ _ ↦ Iff.rfl) Θ₂.body).mp h2⟩⟩
    have ha := (eso_realize_alls _ _).mp hlink a
    let _ := esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs)
    have h0 : r0.Realize Empty.elim a ↔ a ∈ R := by
      change esoConsRel (fun a ↦ a ∈ R) Rs 0 a ↔ _; rfl
    have h1a : r1.Realize Empty.elim a ↔ a ∈ R₁ := by
      change esoConsRel (fun a ↦ a ∈ R) Rs idx0.succ a ↔ _; rfl
    have h2a : r2.Realize Empty.elim a ↔ a ∈ R₂ := by
      change esoConsRel (fun a ↦ a ∈ R) Rs idx1.succ a ↔ _; rfl
    cases isAnd
    · exact ((BoundedFormula.realize_iff.mp ha).trans
        (BoundedFormula.realize_sup.trans (or_congr h1a h2a))).symm.trans h0 |>.symm
    · exact ((BoundedFormula.realize_iff.mp ha).trans
        (BoundedFormula.realize_inf.trans (and_congr h1a h2a))).symm.trans h0 |>.symm
  · rintro ⟨R₁, R₂, hlink, ⟨Rs₁, h1⟩, ⟨Rs₂, h2⟩⟩
    let Rs : ∀ k : Fin as.length, (Fin as[k] → M) → Prop :=
      esoConsRel (fun a ↦ a ∈ R₁) (esoConsRel (fun a ↦ a ∈ R₂) (esoAppendRel Rs₁ Rs₂))
    refine ⟨Rs, ?_⟩
    change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
      ((r0.iff (if isAnd then r1 ⊓ r2 else r1 ⊔ r2)).alls ⊓
        (esoEmbed L f₁ hf₁).onSentence Θ₁.body ⊓
        (esoEmbed L f₂ hf₂).onSentence Θ₂.body)
    rw [eso_realize_inf, eso_realize_inf]
    refine ⟨⟨?_, (realize_esoEmbed_cons f₁ hf₁ _ _ _
        (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R₁) a)
        (fun i a ↦ iff_of_eq (by
          change esoAppendRel Rs₁ Rs₂ (finLeft i)
            (a ∘ Fin.cast (getElem_finLeft i).symm) = Rs₁ i a
          exact esoAppendRel_left Rs₁ Rs₂ i a)) Θ₁.body).mpr h1⟩,
      (realize_esoEmbed_cons f₂ hf₂ _ _ _
        (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R₂) a)
        (fun j a ↦ iff_of_eq (by
          change esoAppendRel Rs₁ Rs₂ (finRight j)
            (a ∘ Fin.cast (getElem_finRight j).symm) = Rs₂ j a
          exact esoAppendRel_right Rs₁ Rs₂ j a)) Θ₂.body).mpr h2⟩
    rw [eso_realize_alls]; intro a
    let _ := esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs)
    have h0 : r0.Realize Empty.elim a ↔ a ∈ R := by
      change esoConsRel (fun a ↦ a ∈ R) Rs 0 a ↔ _; rfl
    have h1a : r1.Realize Empty.elim a ↔ a ∈ R₁ := by
      change esoConsRel (fun a ↦ a ∈ R) Rs 1 a ↔ _; rfl
    have h2a : r2.Realize Empty.elim a ↔ a ∈ R₂ := by
      change esoConsRel (fun a ↦ a ∈ R) Rs 2 a ↔ _; rfl
    cases isAnd
    · exact BoundedFormula.realize_iff.mpr
        (h0.trans ((hlink a).trans (BoundedFormula.realize_sup.trans (or_congr h1a h2a)).symm))
    · exact BoundedFormula.realize_iff.mpr
        (h0.trans ((hlink a).trans (BoundedFormula.realize_inf.trans (and_congr h1a h2a)).symm))

private def esoExtIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₁).length → Fin (n :: (as₁ ++ as₂)).length :=
  Fin.cases 0 fun i ↦ (finLeft i).succ

private def esoExtIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) :
    Fin (n :: as₂).length → Fin (n :: (as₁ ++ as₂)).length :=
  Fin.cases 0 fun j ↦ (finRight j).succ

private lemma getElem_esoExtIdx₁ {n : ℕ} (as₁ as₂ : List ℕ) (i : Fin (n :: as₁).length) :
    (n :: as₁)[i] = (n :: (as₁ ++ as₂))[esoExtIdx₁ as₁ as₂ i] :=
  Fin.cases rfl (fun k ↦ getElem_finLeft k) i

private lemma getElem_esoExtIdx₂ {n : ℕ} (as₁ as₂ : List ℕ) (j : Fin (n :: as₂).length) :
    (n :: as₂)[j] = (n :: (as₁ ++ as₂))[esoExtIdx₂ as₁ as₂ j] :=
  Fin.cases rfl (fun k ↦ getElem_finRight k) j

private def esoExtOp (isAnd : Bool) {n : ℕ} (Θ₁ Θ₂ : ESOFormula L n) : ESOFormula L n :=
  let b₁ := (esoEmbed L (esoExtIdx₁ _ _) (getElem_esoExtIdx₁ _ _)).onSentence Θ₁.body
  let b₂ := (esoEmbed L (esoExtIdx₂ _ _) (getElem_esoExtIdx₂ _ _)).onSentence Θ₂.body
  { arities := Θ₁.arities ++ Θ₂.arities, body := if isAnd then b₁ ⊓ b₂ else b₁ ⊔ b₂ }

private lemma realize_esoExtOp [L.Structure M] (isAnd : Bool) {n : ℕ}
    (Θ₁ Θ₂ : ESOFormula L n) (R : Set (Fin n → M)) :
    (esoExtOp isAnd Θ₁ Θ₂).Realize M R ↔
      if isAnd then Θ₁.Realize M R ∧ Θ₂.Realize M R else Θ₁.Realize M R ∨ Θ₂.Realize M R := by
  let as := Θ₁.arities ++ Θ₂.arities
  let f₁ := esoExtIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let f₂ := esoExtIdx₂ (n := n) Θ₁.arities Θ₂.arities
  let hf₁ := getElem_esoExtIdx₁ (n := n) Θ₁.arities Θ₂.arities
  let hf₂ := getElem_esoExtIdx₂ (n := n) Θ₁.arities Θ₂.arities
  have emb₁ : ∀ Rs₁ Rs₂,
      @Sentence.Realize _ M (esoStructure L (n :: as)
        (esoConsRel (fun a ↦ a ∈ R) (esoAppendRel Rs₁ Rs₂)))
        ((esoEmbed L f₁ hf₁).onSentence Θ₁.body) ↔
      @Sentence.Realize _ M (esoStructure L (n :: Θ₁.arities) (esoConsRel (fun a ↦ a ∈ R) Rs₁))
        Θ₁.body := fun Rs₁ Rs₂ ↦
    realize_esoEmbed_cons f₁ hf₁ _ _ _ (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R) a)
      (fun i a ↦ iff_of_eq (by
        change esoAppendRel Rs₁ Rs₂ (finLeft i) (a ∘ Fin.cast (getElem_finLeft i).symm) = Rs₁ i a
        exact esoAppendRel_left Rs₁ Rs₂ i a)) Θ₁.body
  have emb₂ : ∀ Rs₁ Rs₂,
      @Sentence.Realize _ M (esoStructure L (n :: as)
        (esoConsRel (fun a ↦ a ∈ R) (esoAppendRel Rs₁ Rs₂)))
        ((esoEmbed L f₂ hf₂).onSentence Θ₂.body) ↔
      @Sentence.Realize _ M (esoStructure L (n :: Θ₂.arities) (esoConsRel (fun a ↦ a ∈ R) Rs₂))
        Θ₂.body := fun Rs₁ Rs₂ ↦
    realize_esoEmbed_cons f₂ hf₂ _ _ _ (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R) a)
      (fun j a ↦ iff_of_eq (by
        change esoAppendRel Rs₁ Rs₂ (finRight j)
          (a ∘ Fin.cast (getElem_finRight j).symm) = Rs₂ j a
        exact esoAppendRel_right Rs₁ Rs₂ j a)) Θ₂.body
  have fwd : ∀ (Rs : ∀ k : Fin as.length, (Fin as[k] → M) → Prop),
      (@Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
          ((esoEmbed L f₁ hf₁).onSentence Θ₁.body) → Θ₁.Realize M R) ∧
      (@Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
          ((esoEmbed L f₂ hf₂).onSentence Θ₂.body) → Θ₂.Realize M R) :=
    fun Rs ↦ ⟨fun h ↦ ⟨fun i a ↦ Rs (finLeft i) (a ∘ Fin.cast (getElem_finLeft i).symm),
        (realize_esoEmbed_cons f₁ hf₁ _ _ _ (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R) a)
          (fun _ _ ↦ Iff.rfl) Θ₁.body).mp h⟩,
      fun h ↦ ⟨fun j a ↦ Rs (finRight j) (a ∘ Fin.cast (getElem_finRight j).symm),
        (realize_esoEmbed_cons f₂ hf₂ _ _ _ (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R) a)
          (fun _ _ ↦ Iff.rfl) Θ₂.body).mp h⟩⟩
  cases isAnd
  · constructor
    · rintro ⟨Rs, hbody⟩
      change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
        ((esoEmbed L f₁ hf₁).onSentence Θ₁.body ⊔ (esoEmbed L f₂ hf₂).onSentence Θ₂.body) at hbody
      exact ((eso_realize_sup _ _ _).mp hbody).imp (fwd Rs).1 (fwd Rs).2
    · rintro (⟨Rs₁, h1⟩ | ⟨Rs₂, h2⟩)
      · refine ⟨@esoAppendRel _ _ Θ₂.arities Rs₁ (fun _ _ ↦ False), ?_⟩
        change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) _))
          ((esoEmbed L f₁ hf₁).onSentence Θ₁.body ⊔ (esoEmbed L f₂ hf₂).onSentence Θ₂.body)
        rw [eso_realize_sup]; exact Or.inl ((emb₁ _ _).mpr h1)
      · refine ⟨@esoAppendRel _ Θ₁.arities _ (fun _ _ ↦ False) Rs₂, ?_⟩
        change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) _))
          ((esoEmbed L f₁ hf₁).onSentence Θ₁.body ⊔ (esoEmbed L f₂ hf₂).onSentence Θ₂.body)
        rw [eso_realize_sup]; exact Or.inr ((emb₂ _ _).mpr h2)
  · constructor
    · rintro ⟨Rs, hbody⟩
      change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
        ((esoEmbed L f₁ hf₁).onSentence Θ₁.body ⊓ (esoEmbed L f₂ hf₂).onSentence Θ₂.body) at hbody
      have h := (eso_realize_inf _ _ _).mp hbody; exact ⟨(fwd Rs).1 h.1, (fwd Rs).2 h.2⟩
    · rintro ⟨⟨Rs₁, h1⟩, ⟨Rs₂, h2⟩⟩
      refine ⟨esoAppendRel Rs₁ Rs₂, ?_⟩
      change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) _))
        ((esoEmbed L f₁ hf₁).onSentence Θ₁.body ⊓ (esoEmbed L f₂ hf₂).onSentence Θ₂.body)
      rw [eso_realize_inf]; exact ⟨(emb₁ _ _).mpr h1, (emb₂ _ _).mpr h2⟩

private def esoQuantPair {n m : ℕ} (Θ : ESOFormula L m)
    (link : (esoLang L (n :: m :: Θ.arities)).Sentence) : ESOFormula L n :=
  let emb := esoEmbed L (as₁ := m :: Θ.arities) (as₂ := n :: m :: Θ.arities) Fin.succ fun _ ↦ rfl
  { arities := m :: Θ.arities, body := link ⊓ emb.onSentence Θ.body }

private lemma realize_esoQuantPair_iff [L.Structure M] {n m : ℕ}
    (P : Set (Fin m → M) → Prop) (Θ : ESOFormula L m) (R : Set (Fin n → M))
    (link : (esoLang L (n :: m :: Θ.arities)).Sentence)
    (hlink : ∀ (R_Y : Set (Fin m → M))
      (Rs' : ∀ i : Fin Θ.arities.length, (Fin Θ.arities[i] → M) → Prop),
      @Sentence.Realize _ M
        (esoStructure L (n :: m :: Θ.arities)
          (esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')))
        link ↔ P R_Y) :
    (esoQuantPair Θ link).Realize M R ↔ ∃ R_Y : Set (Fin m → M), P R_Y ∧ Θ.Realize M R_Y := by
  let as := m :: Θ.arities
  let emb := esoEmbed L (as₁ := as) (as₂ := n :: as) Fin.succ fun _ ↦ rfl
  constructor
  · rintro ⟨Rs, hbody⟩
    change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
      (link ⊓ emb.onSentence Θ.body) at hbody
    obtain ⟨hl, hsub⟩ := (eso_realize_inf _ _ _).mp hbody
    let Rs0 : ∀ i : Fin as.length, (Fin as[i] → M) → Prop := Rs
    let R_Y : Set (Fin m → M) := { a | Rs0 0 a }
    have hRs : Rs0 = esoConsRel (fun a ↦ a ∈ R_Y) (fun i ↦ Rs0 i.succ) := by
      funext i a; cases i using Fin.cases <;> rfl
    refine ⟨R_Y, (hlink R_Y (fun i ↦ Rs0 i.succ)).mp (hRs ▸ hl), ⟨fun i ↦ Rs0 i.succ,
      (realize_esoEmbed_cons Fin.succ (fun _ ↦ rfl) _ _ _
        (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R_Y) a) (fun _ _ ↦ Iff.rfl) Θ.body).mp hsub⟩⟩
  · rintro ⟨R_Y, hl, Rs', hsub⟩
    let Rs : ∀ i : Fin as.length, (Fin as[i] → M) → Prop := esoConsRel (fun a ↦ a ∈ R_Y) Rs'
    refine ⟨Rs, ?_⟩
    change @Sentence.Realize _ M (esoStructure L (n :: as) (esoConsRel (fun a ↦ a ∈ R) Rs))
      (link ⊓ emb.onSentence Θ.body)
    rw [eso_realize_inf]
    exact ⟨(hlink R_Y Rs').mpr hl, (realize_esoEmbed_cons Fin.succ (fun _ ↦ rfl) _ _ _
      (fun a ↦ comp_finCast_eq_iff _ (fun x ↦ x ∈ R_Y) a) (fun _ _ ↦ Iff.rfl) Θ.body).mpr hsub⟩

private def esoQuantMem (isAll : Bool) {n : ℕ} (j : Fin n) (Θ : ESOFormula L n) :
    ESOFormula L n :=
  let as := n :: Θ.arities
  let ts : Fin n → (esoLang L (n :: as)).Term (Empty ⊕ Fin (n + 1)) :=
    fun i ↦ Term.var (Sum.inr (if i = j then Fin.last n else i.castSucc))
  let rY := esoRelAtom (L := L) (as := n :: as) 1 rfl ts
  let rX := esoRelAtom (L := L) (as := n :: as) 0 rfl ts
  esoQuantPair Θ ((if isAll then rY.all else rY.ex).iff rX.ex).alls

private lemma realize_esoQuantMem [L.Structure M] (isAll : Bool) {n : ℕ} (j : Fin n)
    (Θ : ESOFormula L n) (R : Set (Fin n → M)) :
    (esoQuantMem isAll j Θ).Realize M R ↔
      ∃ R_Y : Set (Fin n → M),
        (∀ a : Fin n → M,
          (if isAll then ∀ b : M, Function.update a j b ∈ R_Y
           else ∃ b : M, Function.update a j b ∈ R_Y) ↔
            ∃ b : M, Function.update a j b ∈ R) ∧
        Θ.Realize M R_Y := by
  let as := n :: Θ.arities
  let ts : Fin n → (esoLang L (n :: as)).Term (Empty ⊕ Fin (n + 1)) :=
    fun i ↦ Term.var (Sum.inr (if i = j then Fin.last n else i.castSucc))
  let rY := esoRelAtom (L := L) (as := n :: as) 1 rfl ts
  let rX := esoRelAtom (L := L) (as := n :: as) 0 rfl ts
  have hts : ∀ (a : Fin n → M) (b : M),
      (fun i ↦ Fin.snoc (α := fun _ ↦ M) a b (if i = j then Fin.last n else i.castSucc)) =
        Function.update a j b := fun a b ↦ funext fun i ↦ by
    classical
    by_cases h : i = j <;> simp [h]
  refine realize_esoQuantPair_iff _ Θ R _ fun R_Y Rs' ↦ ?_
  rw [eso_realize_alls]; refine forall_congr' fun a ↦ ?_
  let S := esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')
  let _ := esoStructure L (n :: as) S
  have htr : ∀ (b : M) (i : Fin n),
      Term.realize (Sum.elim Empty.elim (Fin.snoc a b)) (ts i) = Function.update a j b i :=
    fun b i ↦ by
      classical
      have h : Term.realize (Sum.elim Empty.elim (Fin.snoc a b)) (ts i) =
          Fin.snoc (α := fun _ ↦ M) a b (if i = j then Fin.last n else i.castSucc) := rfl
      rw [h, ← hts a b]
  have h0 : ∀ b : M, rX.Realize Empty.elim (Fin.snoc a b) ↔ Function.update a j b ∈ R := fun b ↦
    (realize_esoRelAtom S 0 rfl ts (Fin.snoc a b)).trans
      (iff_of_eq (congrArg (S 0) (funext fun i ↦ htr b (i.cast rfl))))
  have h1 : ∀ b : M, rY.Realize Empty.elim (Fin.snoc a b) ↔
      Function.update a j b ∈ R_Y := fun b ↦
    (realize_esoRelAtom S 1 rfl ts (Fin.snoc a b)).trans
      (iff_of_eq (congrArg (S 1) (funext fun i ↦ htr b (i.cast rfl))))
  cases isAll <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact BoundedFormula.realize_iff.trans
      (iff_congr (BoundedFormula.realize_ex.trans (exists_congr h1))
        (BoundedFormula.realize_ex.trans (exists_congr h0)))
  · exact BoundedFormula.realize_iff.trans
      (iff_congr (BoundedFormula.realize_all.trans (forall_congr' h1))
        (BoundedFormula.realize_ex.trans (exists_congr h0)))

private def esoQuantNotMem (isAll : Bool) {n : ℕ} (Θ : ESOFormula L (n + 1)) :
    ESOFormula L n :=
  let as := (n + 1) :: Θ.arities
  let rY := esoRelAtom (L := L) (as := n :: as) 1 rfl (esoVarTuple id)
  let rX := esoRelAtom (L := L) (as := n :: as) 0 rfl (esoVarTuple id)
  esoQuantPair Θ ((if isAll then rY.all else rY.ex).iff rX).alls

private lemma realize_esoQuantNotMem [L.Structure M] (isAll : Bool) {n : ℕ}
    (Θ : ESOFormula L (n + 1)) (R : Set (Fin n → M)) :
    (esoQuantNotMem isAll Θ).Realize M R ↔
      ∃ R_Y : Set (Fin (n + 1) → M),
        (∀ a : Fin n → M,
          (if isAll then ∀ b : M, Fin.snoc a b ∈ R_Y else ∃ b : M, Fin.snoc a b ∈ R_Y) ↔
            a ∈ R) ∧
        Θ.Realize M R_Y := by
  let as := (n + 1) :: Θ.arities
  let rY := esoRelAtom (L := L) (as := n :: as) 1 rfl (esoVarTuple id)
  let rX := esoRelAtom (L := L) (as := n :: as) 0 rfl (esoVarTuple id)
  refine realize_esoQuantPair_iff _ Θ R _ fun R_Y Rs' ↦ ?_
  rw [eso_realize_alls]; refine forall_congr' fun a ↦ ?_
  let S := esoConsRel (fun a ↦ a ∈ R) (esoConsRel (fun a ↦ a ∈ R_Y) Rs')
  let _ := esoStructure L (n :: as) S
  have h0 : rX.Realize Empty.elim a ↔ a ∈ R := by change S 0 a ↔ _; rfl
  have h1 : ∀ b : M, rY.Realize Empty.elim (Fin.snoc a b) ↔ Fin.snoc a b ∈ R_Y := fun b ↦ by
    change S 1 (Fin.snoc a b) ↔ _; rfl
  cases isAll <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact BoundedFormula.realize_iff.trans
      (iff_congr (BoundedFormula.realize_ex.trans (exists_congr h1)) h0)
  · exact BoundedFormula.realize_iff.trans
      (iff_congr (BoundedFormula.realize_all.trans (forall_congr' h1)) h0)

private lemma fv_subset_insert_of_erase [DecidableEq V] {A B : Finset V} {x : V}
    (h : A.erase x ⊆ B) : A ⊆ insert x B := fun v hv ↦ by
  by_cases hvx : v = x
  · subst hvx; exact Finset.mem_insert_self v B
  · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hvx, hv⟩))

private lemma dom_eq_insert_of_erase_eq [DecidableEq V] {d₁ d₂ : Finset V} {x : V}
    (hx : x ∈ d₁) (heq : d₁.erase x = d₂.erase x) : d₁ = insert x d₂ := by
  ext v; by_cases hv : v = x
  · subst hv; simp [hx]
  · simpa [hv] using Finset.ext_iff.mp heq v

/-- Constructive translation of an `mt`-logic formula `φ` along an injective tuple `xs`
covering `fv(φ)` into an existential second-order formula `ESOFormula L n`. -/
noncomputable def mtToESO [DecidableEq V] :
    ∀ {n : ℕ} (xs : Fin n → V) (φ : MtFormula L V),
      φ.fv ⊆ Finset.univ.image xs → ESOFormula L n
  | n, xs, .lit ℓ, hfv =>
      let r0 := esoRelAtom (L := L) (as := [n]) 0 rfl (esoVarTuple id)
      let bf := (esoLHom L [n]).onBoundedFormula (litToBF xs ℓ hfv)
      { arities := [], body := (r0.iff bf).alls }
  | _, xs, .and φ ψ, hfv =>
      esoBinOp true (mtToESO xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtToESO xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .or φ ψ, hfv =>
      esoBinOp false (mtToESO xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtToESO xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .extAnd φ ψ, hfv =>
      esoExtOp true (mtToESO xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtToESO xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .extOr φ ψ, hfv =>
      esoExtOp false (mtToESO xs φ (Finset.Subset.trans Finset.subset_union_left hfv))
        (mtToESO xs ψ (Finset.Subset.trans Finset.subset_union_right hfv))
  | _, xs, .ex x φ, hfv =>
      if hx : x ∈ Finset.univ.image xs then
        esoQuantMem false (Finset.mem_image.mp hx).choose
          (mtToESO xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
      else
        esoQuantNotMem false (mtToESO (Fin.snoc xs x) φ
          (image_snoc xs x ▸ fv_subset_insert_of_erase hfv))
  | _, xs, .all x φ, hfv =>
      if hx : x ∈ Finset.univ.image xs then
        esoQuantMem true (Finset.mem_image.mp hx).choose
          (mtToESO xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
      else
        esoQuantNotMem true (mtToESO (Fin.snoc xs x) φ
          (image_snoc xs x ▸ fv_subset_insert_of_erase hfv))

private lemma mtModels_bin_step [DecidableEq V] [L.Structure M] [Nonempty M]
    (isAnd : Bool) {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs)
    {φ ψ : MtFormula L V} {Θ₁ Θ₂ : ESOFormula L n}
    (ih₁ : ∀ {Y : DomTeam V M}, Y.dom = Finset.univ.image xs →
      (MtModels Y φ ↔ Θ₁.Realize M (Y.relOf xs)))
    (ih₂ : ∀ {Z : DomTeam V M}, Z.dom = Finset.univ.image xs →
      (MtModels Z ψ ↔ Θ₂.Realize M (Z.relOf xs)))
    {X : DomTeam V M} (hdom : X.dom = Finset.univ.image xs) :
    (∃ Y Z : DomTeam V M,
      (if isAnd then X.IsInter Y Z else X.IsUnion Y Z) ∧ MtModels Y φ ∧ MtModels Z ψ) ↔
      (esoBinOp isAnd Θ₁ Θ₂).Realize M (X.relOf xs) := by
  rw [realize_esoBinOp]
  constructor
  · rintro ⟨Y, Z, hYZ, hY, hZ⟩
    have hYd : Y.dom = Finset.univ.image xs := by cases isAnd <;> exact hYZ.1.trans hdom
    have hZd : Z.dom = Finset.univ.image xs := by cases isAnd <;> exact hYZ.2.1.trans hdom
    refine ⟨Y.relOf xs, Z.relOf xs, fun a ↦ ?_, (ih₁ hYd).mp hY, (ih₂ hZd).mp hZ⟩
    simp only [mem_relOf_iff_assignOfTuple hxs hdom, mem_relOf_iff_assignOfTuple hxs hYd,
      mem_relOf_iff_assignOfTuple hxs hZd]
    cases isAnd <;> exact hYZ.2.2 _
  · rintro ⟨R₁, R₂, hlink, h1, h2⟩
    let Y := teamOfRel xs (fun a ↦ a ∈ R₁); let Z := teamOfRel xs (fun a ↦ a ∈ R₂)
    have hYrel : Y.relOf xs = R₁ := relOf_teamOfRel hxs _
    have hZrel : Z.relOf xs = R₂ := relOf_teamOfRel hxs _
    refine ⟨Y, Z, ?_, (ih₁ rfl).mpr (hYrel ▸ h1), (ih₂ rfl).mpr (hZrel ▸ h2)⟩
    have hmem : ∀ s, s ∈ X ↔ if isAnd then s ∈ Y ∧ s ∈ Z else s ∈ Y ∨ s ∈ Z := fun s ↦ by
      by_cases hds : HasDom s (Finset.univ.image xs)
      · rw [eq_assignOfTuple hxs hds, ← mem_relOf_iff_assignOfTuple hxs hdom,
          ← mem_relOf_iff_assignOfTuple hxs (X := Y) rfl,
          ← mem_relOf_iff_assignOfTuple hxs (X := Z) rfl, hYrel, hZrel]
        exact hlink _
      · cases isAnd
        · exact ⟨fun h ↦ absurd (hdom ▸ X.mem_dom s h) hds, fun h ↦ h.elim
            (fun h1 ↦ absurd (Y.mem_dom s h1) hds) (fun h2 ↦ absurd (Z.mem_dom s h2) hds)⟩
        · exact ⟨fun h ↦ absurd (hdom ▸ X.mem_dom s h) hds,
            fun h ↦ absurd (Y.mem_dom s h.1) hds⟩
    cases isAnd <;> exact ⟨hdom.symm, hdom.symm, fun s ↦ by simpa using hmem s⟩

private lemma mtModels_quant_step [DecidableEq V] [L.Structure M] [Nonempty M]
    (isAll : Bool) {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs) (x : V)
    {φ : MtFormula L V} (hfv : φ.fv.erase x ⊆ Finset.univ.image xs)
    (ih : ∀ {m : ℕ} {ys : Fin m → V}, Function.Injective ys →
      (h : φ.fv ⊆ Finset.univ.image ys) → ∀ {Y : DomTeam V M}, Y.dom = Finset.univ.image ys →
      (MtModels Y φ ↔ (mtToESO ys φ h).Realize M (Y.relOf ys)))
    {X : DomTeam V M} (hdom : X.dom = Finset.univ.image xs) :
    (∃ Y : DomTeam V M, x ∈ Y.dom ∧
        (if isAll then Y.teamAll x else Y.teamEx x) = X.teamEx x ∧ MtModels Y φ) ↔
      (if hx : x ∈ Finset.univ.image xs then
          esoQuantMem isAll (Finset.mem_image.mp hx).choose
            (mtToESO xs φ (Finset.insert_eq_of_mem hx ▸ fv_subset_insert_of_erase hfv))
        else esoQuantNotMem isAll (mtToESO (Fin.snoc xs x) φ
            (image_snoc xs x ▸ fv_subset_insert_of_erase hfv))).Realize M (X.relOf xs) := by
  by_cases hx : x ∈ Finset.univ.image xs
  · simp only [hx, ↓reduceDIte, realize_esoQuantMem]
    have hj : xs (Finset.mem_image.mp hx).choose = x := (Finset.mem_image.mp hx).choose_spec.2
    constructor
    · rintro ⟨Y, hxY, hYop, hY⟩
      have hYdom : Y.dom = Finset.univ.image xs := by
        have heq : Y.dom.erase x = X.dom.erase x := by
          cases isAll <;> simpa using congrArg DomTeam.dom hYop
        rw [dom_eq_insert_of_erase_eq hxY heq, hdom, Finset.insert_eq_of_mem hx]
      refine ⟨Y.relOf xs, ?_, (ih hxs _ hYdom).mp hY⟩
      rw [← hj] at hYop; exact (quant_eq_iff_relOf_mem hxs hdom hYdom _ isAll).mp hYop
    · rintro ⟨R_Y, hlink, hY⟩
      let Y := teamOfRel xs (fun a ↦ a ∈ R_Y)
      have hYrel : Y.relOf xs = R_Y := relOf_teamOfRel hxs _
      refine ⟨Y, hx, ?_, (ih hxs _ rfl).mpr (hYrel ▸ hY)⟩
      rw [← hj]; exact (quant_eq_iff_relOf_mem hxs hdom rfl _ isAll).mpr (hYrel ▸ hlink)
  · simp only [hx, ↓reduceDIte, realize_esoQuantNotMem]
    have hsnoc := snoc_injective hxs hx
    constructor
    · rintro ⟨Y, hxY, hYop, hY⟩
      have hYdom : Y.dom = Finset.univ.image (Fin.snoc xs x) := by
        have heq : Y.dom.erase x = X.dom.erase x := by
          cases isAll <;> simpa using congrArg DomTeam.dom hYop
        rw [dom_eq_insert_of_erase_eq hxY heq, hdom, image_snoc]
      refine ⟨Y.relOf (Fin.snoc xs x),
        (quant_eq_iff_relOf_notMem hxs hx hdom hYdom isAll).mp hYop, (ih hsnoc _ hYdom).mp hY⟩
    · rintro ⟨R_Y, hlink, hY⟩
      let Y := teamOfRel (Fin.snoc xs x) (fun a ↦ a ∈ R_Y)
      have hYrel : Y.relOf (Fin.snoc xs x) = R_Y := relOf_teamOfRel hsnoc _
      have hxY : x ∈ Y.dom := by
        change x ∈ Finset.univ.image (Fin.snoc xs x); rw [image_snoc]; simp
      refine ⟨Y, hxY, (quant_eq_iff_relOf_notMem hxs hx hdom rfl isAll).mpr (hYrel ▸ hlink),
        (ih hsnoc _ rfl).mpr (hYrel ▸ hY)⟩

private lemma mtModels_iff_realize_mtToESO [DecidableEq V] [L.Structure M] [Nonempty M]
    {n : ℕ} {xs : Fin n → V} (hxs : Function.Injective xs) {φ : MtFormula L V}
    (hfv : φ.fv ⊆ Finset.univ.image xs) {X : DomTeam V M} (hdom : X.dom = Finset.univ.image xs) :
    MtModels X φ ↔ (mtToESO xs φ hfv).Realize M (X.relOf xs) := by
  induction φ generalizing n xs X with
  | lit ℓ =>
    have hfv' : ℓ.fv ⊆ Finset.univ.image xs := hfv
    simp only [mtToESO, ESOFormula.realize_iff, mtModels_lit]
    constructor
    · intro h
      refine ⟨fun i ↦ Fin.elim0 (i.cast rfl), ?_⟩
      change @Sentence.Realize _ M (esoStructure L [n] (esoConsRel (fun a ↦ a ∈ X.relOf xs) _))
        ((esoRelAtom (L := L) (as := [n]) 0 rfl (esoVarTuple id)).iff
          ((esoLHom L [n]).onBoundedFormula (litToBF xs ℓ hfv'))).alls
      rw [eso_realize_alls]; intro a
      let _ := esoStructure L [n]
        (esoConsRel (fun a ↦ a ∈ X.relOf xs) fun i ↦ Fin.elim0 (i.cast rfl))
      exact BoundedFormula.realize_iff.mpr (by
        rw [realize_esoRelAtom, realize_esoLHom_boundedFormula]
        exact (mem_relOf_iff_assignOfTuple hxs hdom a).trans
          ((h (assignOfTuple xs a) (hdom ▸ hasDom_assignOfTuple xs a)).trans
            (realize_litToBF hxs a ℓ hfv').symm))
    · rintro ⟨Rs, hbody⟩ s hds
      have hbody' : @Sentence.Realize _ M
          (esoStructure L [n] (esoConsRel (fun a ↦ a ∈ X.relOf xs) Rs))
          ((esoRelAtom (L := L) (as := [n]) 0 rfl (esoVarTuple id)).iff
            ((esoLHom L [n]).onBoundedFormula (litToBF xs ℓ hfv'))).alls := hbody
      let a := fun i : Fin n ↦ toTotal s (xs i)
      let S := esoConsRel (fun a ↦ a ∈ X.relOf xs) Rs
      let _ := esoStructure L [n] S
      have ha := BoundedFormula.realize_iff.mp ((eso_realize_alls S _).mp hbody' a)
      have ha' := (realize_esoRelAtom S 0 rfl (esoVarTuple id) a).symm.trans
        (ha.trans (realize_esoLHom_boundedFormula S (litToBF xs ℓ hfv') a))
      have hl : S 0 (fun j ↦ @Term.realize _ M (esoStructure L [n] S) (Empty ⊕ Fin n)
          (Sum.elim Empty.elim a) (esoVarTuple (L := L) (as := [n]) id (j.cast rfl))) ↔
          s ∈ X := by
        change a ∈ X.relOf xs ↔ s ∈ X
        rw [mem_relOf_iff_assignOfTuple hxs hdom, ← eq_assignOfTuple hxs (hdom ▸ hds)]
      have hr : (litToBF xs ℓ hfv').Realize Empty.elim a ↔ ℓ.Realize (toTotal s) := by
        rw [realize_litToBF hxs a ℓ hfv', ← eq_assignOfTuple hxs (hdom ▸ hds)]
      exact hl.symm.trans (ha'.trans hr)
  | and _ _ ih₁ ih₂ =>
    exact (mtModels_and X _ _).trans (mtModels_bin_step true hxs (ih₁ hxs _) (ih₂ hxs _) hdom)
  | or _ _ ih₁ ih₂ =>
    exact (mtModels_or X _ _).trans (mtModels_bin_step false hxs (ih₁ hxs _) (ih₂ hxs _) hdom)
  | extAnd _ _ ih₁ ih₂ =>
    simp only [mtToESO, realize_esoExtOp, ↓reduceIte, mtModels_extAnd]
    exact and_congr (ih₁ hxs _ hdom) (ih₂ hxs _ hdom)
  | extOr _ _ ih₁ ih₂ =>
    simp only [mtToESO, realize_esoExtOp, Bool.false_eq_true, ↓reduceIte, mtModels_extOr]
    exact or_congr (ih₁ hxs _ hdom) (ih₂ hxs _ hdom)
  | ex x _ ih =>
    exact (mtModels_ex X x _).trans
      (mtModels_quant_step false hxs x hfv (fun h h' ↦ ih h h') hdom)
  | all x _ ih =>
    exact (mtModels_all X x _).trans
      (mtModels_quant_step true hxs x hfv (fun h h' ↦ ih h h') hdom)

/-- `quantifiers_by_teams_arxiv.tex` Proposition (lines 493–498): every `mt`-logic formula `φ`
with free variables covered by an injective `n`-tuple `xs` translates to an existential
second-order (`Σ₁¹`) formula `Θ : ESOFormula L n` satisfying
`M, X ⊨_mt φ ↔ (M, X.relOf xs) ⊨ Θ` uniformly over all nonempty `L`-structures `M`. -/
theorem exists_esoFormula_mtModels [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    (hxs : Function.Injective xs) (φ : MtFormula L V) (hfv : φ.fv ⊆ Finset.univ.image xs) :
    ∃ Θ : ESOFormula L n,
      ∀ (M : Type v) [L.Structure M] [Nonempty M] (X : DomTeam V M),
        X.dom = Finset.univ.image xs → (MtModels X φ ↔ Θ.Realize M (X.relOf xs)) :=
  ⟨mtToESO xs φ hfv, fun _ _ _ _ hdom ↦ mtModels_iff_realize_mtToESO hxs hfv hdom⟩

/-- Sentence corollary of `exists_esoFormula_mtModels`: every `mt`-logic sentence (`fv(φ) = ∅`)
translates to an existential second-order sentence `Θ : ESOSentence L`. -/
theorem exists_esoSentence_mtModels [DecidableEq V] (φ : MtFormula L V) (hfv : φ.fv = ∅) :
    ∃ Θ : ESOSentence L,
      ∀ (M : Type v) [L.Structure M] [Nonempty M], MtModelsSentence (M := M) φ ↔ Θ.Realize M := by
  have hsub : φ.fv ⊆ Finset.univ.image (Fin.elim0 : Fin 0 → V) := by simp [hfv]
  let Θ₀ := mtToESO (Fin.elim0 : Fin 0 → V) φ hsub
  let r0 : (esoLang L (0 :: Θ₀.arities)).Sentence :=
    esoRelAtom (L := L) (as := 0 :: Θ₀.arities) 0 rfl Fin.elim0
  refine ⟨⟨0 :: Θ₀.arities, r0 ⊓ Θ₀.body⟩, fun M _ _ ↦ ?_⟩
  have hrel : (DomTeam.singletonEmpty : DomTeam V M).relOf Fin.elim0 = Set.univ := by
    ext a
    simp only [DomTeam.mem_relOf_iff, DomTeam.mem_singletonEmpty_iff, Set.mem_univ, iff_true]
    exact ⟨fun _ ↦ none, rfl, fun i ↦ Fin.elim0 i⟩
  rw [mtModelsSentence_iff,
    mtModels_iff_realize_mtToESO (xs := Fin.elim0) (fun i ↦ Fin.elim0 i) hsub (by simp),
    hrel, ESOFormula.realize_iff, ESOSentence.realize_iff]
  constructor
  · rintro ⟨Rs, hbody⟩
    refine ⟨esoConsRel (fun _ ↦ True) Rs, ?_⟩
    change @Sentence.Realize _ M
      (esoStructure L (0 :: Θ₀.arities) (esoConsRel (fun _ ↦ True) Rs)) (r0 ⊓ Θ₀.body)
    rw [eso_realize_inf]; exact ⟨(realize_esoRelAtom0_sentence _).mpr trivial, hbody⟩
  · rintro ⟨Rs, hbody⟩
    have hbody' : @Sentence.Realize _ M (esoStructure L (0 :: Θ₀.arities) Rs) (r0 ⊓ Θ₀.body) :=
      hbody
    obtain ⟨hr, hsub'⟩ := (eso_realize_inf _ _ _).mp hbody'
    have hr' := (realize_esoRelAtom0_sentence Rs).mp hr
    have hRs : esoConsRel (fun a ↦ a ∈ (Set.univ : Set (Fin 0 → M)))
        (fun i ↦ Rs i.succ) = Rs := by
      funext i a; cases i using Fin.cases with
      | zero =>
        have ha : a = Fin.elim0 := funext fun ⟨k, hk⟩ ↦ absurd hk (Nat.not_lt_zero k)
        exact propext ⟨fun _ ↦ ha ▸ hr', fun _ ↦ Set.mem_univ _⟩
      | succ j => rfl
    exact ⟨fun i ↦ Rs i.succ, hRs ▸ hsub'⟩

end MtToESO

end

end Papers.arxiv_2404_17295
