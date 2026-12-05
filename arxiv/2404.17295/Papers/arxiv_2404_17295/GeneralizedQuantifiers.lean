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

public import Mathlib.SetTheory.Cardinal.Basic
public import Papers.arxiv_2404_17295.Teams
public import Papers.arxiv_2404_17295.FOFormula
public import Papers.arxiv_2404_17295.DependenceLogic
public import Papers.arxiv_2404_17295.MtLogic

/-!
# Generalized Quantifiers in Team Semantics (`FO(Q)`, `mt(Q)`, and `D(Q)`)

Formalization of Section 3 (*Generalized quantifiers*) definitions, characterizations,
conservativity, and iteration from Engström's *"Generalized quantifiers using team semantics"*
(`quantifiers_by_teams_arxiv.tex`, lines 824–966): Lindström quantifiers, standard examples
(`GQ.exists`, `GQ.forall`, `GQ.existsUnique`, `GQ.atMostOne`, `GQ.most`, `GQ.most₂`,
`GQ.iter`), team operator `DomTeam.teamGQ`, `FO(Q)`, `mt(Q)`, and `D(Q)` syntax/semantics,
repaired arity-increasing characterizations (`mtQModels_gq_iff_full`,
`dqModels_gq_iff_of_not_mem_empty`), conservativity (`mtQModels_ofFOQFormula_iff`), and
iterated quantifiers (`mtQModels_iter_iff`). (`ESO(Q)` translations and formula-level separation
build on this module downstream.)
-/

namespace Papers.arxiv_2404_17295

open FirstOrder FirstOrder.Language

universe u w uq u' v

/-! ## Section 1: Generalized Quantifiers and Standard Examples -/

@[expose] public section

/-- A Lindström generalized quantifier of type `⟨n⟩` over domains in universe `v`. -/
structure GeneralizedQuantifier (n : ℕ) : Type (v + 1) where
  /-- Local quantifier membership `R ∈ Q_M`. -/
  mem : ∀ (M : Type v), Set (Fin n → M) → Prop
  /-- Closure under bijective images along `e : M ≃ N`. -/
  iso_inv : ∀ {M N : Type v} (e : M ≃ N) {R : Set (Fin n → M)},
    mem M R → mem N ((fun g ↦ e ∘ g) '' R)

/-- A Lindström generalized quantifier of binary relational type `⟨n₁, n₂⟩`. -/
structure GeneralizedQuantifier₂ (n₁ n₂ : ℕ) : Type (v + 1) where
  /-- Local quantifier membership `(A, B) ∈ Q_M`. -/
  mem : ∀ (M : Type v), Set (Fin n₁ → M) → Set (Fin n₂ → M) → Prop
  /-- Closure under bijective images along `e : M ≃ N`. -/
  iso_inv : ∀ {M N : Type v} (e : M ≃ N) {R₁ : Set (Fin n₁ → M)} {R₂ : Set (Fin n₂ → M)},
    mem M R₁ R₂ → mem N ((fun g ↦ e ∘ g) '' R₁) ((fun g ↦ e ∘ g) '' R₂)

/-- Monotone increasing generalized quantifier: `R ∈ Q_M` and `R ⊆ S` imply `S ∈ Q_M`. -/
def GeneralizedQuantifier.IsMonotoneIncreasing {n : ℕ} (Q : GeneralizedQuantifier.{v} n) : Prop :=
  ∀ (M : Type v) {R S : Set (Fin n → M)}, R ⊆ S → Q.mem M R → Q.mem M S

end

public section

lemma GeneralizedQuantifier.isMonotoneIncreasing_iff {n : ℕ} (Q : GeneralizedQuantifier.{v} n) :
    Q.IsMonotoneIncreasing ↔
      ∀ (M : Type v) {R S : Set (Fin n → M)}, R ⊆ S → Q.mem M R → Q.mem M S := Iff.rfl

private lemma equiv_comp_inj {M N : Type v} {n : ℕ} (e : M ≃ N) :
    Function.Injective (fun g : Fin n → M ↦ e ∘ g) :=
  fun _ _ h ↦ funext fun i ↦ e.injective (congrFun h i)

lemma GeneralizedQuantifier.mem_image_equiv_iff {n : ℕ} (Q : GeneralizedQuantifier.{v} n)
    {M N : Type v} (e : M ≃ N) (R : Set (Fin n → M)) :
    Q.mem N ((fun g ↦ e ∘ g) '' R) ↔ Q.mem M R := by
  refine ⟨fun h ↦ ?_, Q.iso_inv e⟩
  have hsymm : (fun g ↦ e.symm ∘ g) '' ((fun g ↦ e ∘ g) '' R) = R := by
    ext g; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨_, hh, heq⟩ ↦ (funext fun i ↦ by simpa using congrFun heq i) ▸ hh,
      fun hg ↦ ⟨g, hg, by ext i; simp⟩⟩
  simpa [hsymm] using Q.iso_inv e.symm h

namespace GQ

/-- The existential quantifier `∃` of type `⟨1⟩`. -/
@[expose] def «exists» : GeneralizedQuantifier.{v} 1 where
  mem _ R := R.Nonempty; iso_inv _ _ h := h.image _

/-- The universal quantifier `∀` of type `⟨1⟩`. -/
@[expose] def «forall» : GeneralizedQuantifier.{v} 1 where
  mem _ R := R = Set.univ
  iso_inv e _ h := by
    subst h; ext g; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm ∘ g, trivial, by ext i; simp⟩⟩

/-- The unique-existence quantifier `∃!` of type `⟨1⟩`. -/
@[expose] def existsUnique : GeneralizedQuantifier.{v} 1 where
  mem _ R := ∃! g, g ∈ R
  iso_inv e _ := fun ⟨g, hg, hu⟩ ↦
    ⟨e ∘ g, ⟨g, hg, rfl⟩, fun _ ⟨g', hg', h⟩ ↦ h ▸ congrArg (e ∘ ·) (hu g' hg')⟩

/-- The at-most-one quantifier `∃≤1` of type `⟨1⟩`. -/
@[expose] def atMostOne : GeneralizedQuantifier.{v} 1 where
  mem _ R := R.Subsingleton
  iso_inv _ _ h := fun _ ⟨_, h₁, e₁⟩ _ ⟨_, h₂, e₂⟩ ↦ e₁ ▸ e₂ ▸ congrArg _ (h h₁ h₂)

/-- The binary majority quantifier `most = {(M, A, B) | |A ∩ B| ≥ |A \ B|}`. -/
@[expose] def most₂ : GeneralizedQuantifier₂.{v} 1 1 where
  mem _ A B := Cardinal.mk ↑(A \ B) ≤ Cardinal.mk ↑(A ∩ B)
  iso_inv e R₁ R₂ h := by
    have hinj := equiv_comp_inj (n := 1) e
    rw [← Set.image_sdiff hinj, ← Set.image_inter hinj,
      Cardinal.mk_congr (Equiv.Set.imageOfInjOn _ (R₁ \ R₂) hinj.injOn).symm,
      Cardinal.mk_congr (Equiv.Set.imageOfInjOn _ (R₁ ∩ R₂) hinj.injOn).symm]; exact h

/-- The unary majority quantifier `most` of type `⟨1⟩`: `|R| ≥ |Rᶜ|`. -/
@[expose] def most : GeneralizedQuantifier.{v} 1 where
  mem _ R := Cardinal.mk ↑(Rᶜ) ≤ Cardinal.mk ↑R
  iso_inv e R h := by
    have hinj := equiv_comp_inj (n := 1) e
    have hc : ((fun g : Fin 1 → _ ↦ e ∘ g) '' R)ᶜ = (fun g ↦ e ∘ g) '' Rᶜ := by
      ext g; simp only [Set.mem_compl_iff, Set.mem_image]
      exact ⟨fun hg ↦ ⟨e.symm ∘ g, fun hm ↦ hg ⟨_, hm, by ext i; simp⟩, by ext i; simp⟩,
        fun ⟨_, hh, he⟩ ⟨_, hh', he'⟩ ↦ hh (equiv_comp_inj e (he'.trans he.symm) ▸ hh')⟩
    rw [hc, Cardinal.mk_congr (Equiv.Set.imageOfInjOn _ Rᶜ hinj.injOn).symm,
      Cardinal.mk_congr (Equiv.Set.imageOfInjOn _ R hinj.injOn).symm]; exact h

/-- Iteration `Q₁ · Q₂` of two type `⟨1⟩` quantifiers (`quantifiers_by_teams_arxiv.tex`, L954). -/
@[expose] def iter (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) : GeneralizedQuantifier.{v} 2 where
  mem M R := Q₁.mem M { a : Fin 1 → M | Q₂.mem M { b : Fin 1 → M | ![a 0, b 0] ∈ R } }
  iso_inv {M N} e R h := by
    have hset : { a : Fin 1 → N |
        Q₂.mem N { b : Fin 1 → N | ![a 0, b 0] ∈ (fun g ↦ e ∘ g) '' R } } =
      (fun g ↦ e ∘ g) '' { a : Fin 1 → M | Q₂.mem M { b : Fin 1 → M | ![a 0, b 0] ∈ R } } := by
      ext a
      have hfib : { b : Fin 1 → N | ![a 0, b 0] ∈ (fun g ↦ e ∘ g) '' R } =
          (fun g ↦ e ∘ g) '' { b : Fin 1 → M | ![e.symm (a 0), b 0] ∈ R } := by
        ext b; simp only [Set.mem_ofPred_eq, Set.mem_image]
        refine ⟨fun ⟨g, hg, hge⟩ ↦ ⟨fun _ ↦ g 1, ?_, funext fun i ↦ by
            rw [Fin.eq_zero i]; exact congrFun hge 1⟩,
          fun ⟨b', hb', hbe⟩ ↦ ⟨![e.symm (a 0), b' 0], hb', funext fun i ↦ by
            cases i using Fin.cases with
            | zero => simp | succ j => rw [Fin.eq_zero j]; simpa using congrFun hbe 0⟩⟩
        have h0 : e (g 0) = a 0 := congrFun hge 0
        rwa [show ![e.symm (a 0), g 1] = g from funext fun i ↦ by
          cases i using Fin.cases with
          | zero => simp [← h0] | succ j => rw [Fin.eq_zero j]; simp]
      change Q₂.mem N { b : Fin 1 → N | ![a 0, b 0] ∈ (fun g ↦ e ∘ g) '' R } ↔ _
      rw [hfib, Q₂.mem_image_equiv_iff e]; simp only [Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ha ↦ ⟨e.symm ∘ a, ha, by ext i; simp⟩,
        fun ⟨_, ha', heq⟩ ↦ by rw [← heq]; simpa using ha'⟩
    change Q₁.mem N { a : Fin 1 → N |
      Q₂.mem N { b : Fin 1 → N | ![a 0, b 0] ∈ (fun g ↦ e ∘ g) '' R } }
    rw [hset]; exact Q₁.iso_inv e h

@[simp] lemma mem_exists_iff (M : Type v) (R : Set (Fin 1 → M)) :
    GQ.exists.mem M R ↔ R.Nonempty := Iff.rfl
@[simp] lemma mem_forall_iff (M : Type v) (R : Set (Fin 1 → M)) :
    GQ.forall.mem M R ↔ R = Set.univ := Iff.rfl
@[simp] lemma mem_existsUnique_iff (M : Type v) (R : Set (Fin 1 → M)) :
    GQ.existsUnique.mem M R ↔ ∃! g, g ∈ R := Iff.rfl
@[simp] lemma mem_atMostOne_iff (M : Type v) (R : Set (Fin 1 → M)) :
    GQ.atMostOne.mem M R ↔ R.Subsingleton := Iff.rfl
@[simp] lemma mem_most_iff (M : Type v) (R : Set (Fin 1 → M)) :
    GQ.most.mem M R ↔ Cardinal.mk ↑(Rᶜ) ≤ Cardinal.mk ↑R := Iff.rfl
@[simp] lemma mem_most₂_iff (M : Type v) (A B : Set (Fin 1 → M)) :
    GQ.most₂.mem M A B ↔ Cardinal.mk ↑(A \ B) ≤ Cardinal.mk ↑(A ∩ B) := Iff.rfl
@[simp] lemma mem_iter_iff (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) (M : Type v)
    (R : Set (Fin 2 → M)) : (GQ.iter Q₁ Q₂).mem M R ↔
      Q₁.mem M { a : Fin 1 → M | Q₂.mem M { b : Fin 1 → M | ![a 0, b 0] ∈ R } } := Iff.rfl

lemma exists_isMonotoneIncreasing : GQ.exists.{v}.IsMonotoneIncreasing :=
  fun _ _ _ hsub hne ↦ hne.mono hsub
lemma forall_isMonotoneIncreasing : GQ.forall.{v}.IsMonotoneIncreasing :=
  fun _ _ _ hsub huniv ↦ Set.eq_univ_of_subset hsub huniv
lemma most_isMonotoneIncreasing : GQ.most.{v}.IsMonotoneIncreasing :=
  fun _ _ _ hsub hR ↦
    (Cardinal.mk_le_mk_of_subset (Set.compl_subset_compl.mpr hsub)).trans
      (hR.trans (Cardinal.mk_le_mk_of_subset hsub))

end GQ

/-! ## Section 2: Tuple Operations and `DomTeam.teamGQ` -/

section TupleOps

variable {V : Type u'} {M : Type v}

/-- The finite set of variables occurring in `xs : Fin n → V`. -/
@[expose] def tupleFinset [DecidableEq V] {n : ℕ} (xs : Fin n → V) : Finset V :=
  Finset.univ.image xs

/-- The list of variables `[xs 0, ..., xs (n - 1)]`. -/
@[expose] def tupleList {n : ℕ} (xs : Fin n → V) : List V := List.ofFn xs

@[simp] lemma mem_tupleFinset_iff [DecidableEq V] {n : ℕ} {xs : Fin n → V} {v : V} :
    v ∈ tupleFinset xs ↔ ∃ i : Fin n, xs i = v := by simp [tupleFinset]
@[simp] lemma tupleList_toFinset [DecidableEq V] {n : ℕ} (xs : Fin n → V) :
    (tupleList xs).toFinset = tupleFinset xs := by ext v; simp [tupleList, tupleFinset]
@[simp] lemma tupleFinset_one [DecidableEq V] (x : V) : tupleFinset ![x] = {x} := by
  ext v; simp [tupleFinset, eq_comm]
@[simp] lemma tupleFinset_two [DecidableEq V] (x y : V) : tupleFinset ![x, y] = {x, y} := by
  ext v; simp [tupleFinset, Fin.exists_fin_two, eq_comm]
@[simp] lemma tupleList_one (x : V) : tupleList ![x] = [x] := rfl
@[simp] lemma tupleList_two (x y : V) : tupleList ![x, y] = [x, y] := rfl

private lemma tupleFinset_subset_of_forall [DecidableEq V] {n : ℕ} {xs : Fin n → V}
    {d : Finset V} (h : ∀ j, xs j ∈ d) : tupleFinset xs ⊆ d :=
  Finset.image_subset_iff.mpr fun j _ ↦ h j

/-- Simultaneous update `s[a / xs]`. -/
@[expose] def updateTuple [DecidableEq V] {α : Type*} (s : V → α) :
    ∀ {n : ℕ}, (Fin n → V) → (Fin n → α) → (V → α)
  | 0, _, _ => s
  | _ + 1, xs, a => Function.update (updateTuple s (Fin.tail xs) (Fin.tail a)) (xs 0) (a 0)

/-- Simultaneous partial-assignment update `s[some a / xs]`. -/
@[expose] def updateTupleOpt [DecidableEq V] (s : V → Option M) {n : ℕ}
    (xs : Fin n → V) (a : Fin n → M) : V → Option M :=
  updateTuple s xs (fun i ↦ some (a i))

@[simp] lemma updateTuple_zero [DecidableEq V] {α : Type*} (s : V → α) (xs : Fin 0 → V)
    (a : Fin 0 → α) : updateTuple s xs a = s := rfl
@[simp] lemma updateTuple_one [DecidableEq V] {α : Type*} (s : V → α) (x : V) (a : Fin 1 → α) :
    updateTuple s ![x] a = Function.update s x (a 0) := rfl
@[simp] lemma updateTupleOpt_one [DecidableEq V] (s : V → Option M) (x : V) (a : Fin 1 → M) :
    updateTupleOpt s ![x] a = Function.update s x (some (a 0)) := rfl

lemma updateTuple_apply_of_notMem [DecidableEq V] {α : Type*} (s : V → α) {n : ℕ}
    {xs : Fin n → V} (a : Fin n → α) {v : V} (hv : v ∉ tupleFinset xs) :
    updateTuple s xs a v = s v := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    rw [updateTuple, Function.update_of_ne (fun h ↦ hv (mem_tupleFinset_iff.mpr ⟨0, h.symm⟩))]
    exact ih (Fin.tail a) fun h ↦
      let ⟨i, hi⟩ := mem_tupleFinset_iff.mp h; hv (mem_tupleFinset_iff.mpr ⟨i.succ, hi⟩)

lemma updateTuple_apply_of_inj [DecidableEq V] {α : Type*} (s : V → α) {n : ℕ}
    {xs : Fin n → V} (hinj : Function.Injective xs) (a : Fin n → α) (i : Fin n) :
    updateTuple s xs a (xs i) = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ _ ih =>
    refine Fin.cases (by simp [updateTuple]) (fun j ↦ ?_) i
    rw [updateTuple, Function.update_of_ne (fun h ↦ Fin.succ_ne_zero j (hinj h))]
    exact ih (fun _ _ h ↦ Fin.succ_injective _ (hinj h)) (Fin.tail a) j

lemma toTotal_updateTupleOpt [Nonempty M] [DecidableEq V] (s : V → Option M) {n : ℕ}
    (xs : Fin n → V) (a : Fin n → M) :
    toTotal (updateTupleOpt s xs a) = updateTuple (toTotal s) xs a := by
  induction n with
  | zero => rfl
  | succ _ ih =>
    change toTotal (Function.update (updateTupleOpt s (Fin.tail xs) (Fin.tail a))
      (xs 0) (some (a 0))) = _
    rw [toTotal_update, ih]; rfl

lemma hasDom_updateTupleOpt [DecidableEq V] {s : V → Option M} {d : Finset V}
    (hs : HasDom s d) {n : ℕ} (xs : Fin n → V) (a : Fin n → M) :
    HasDom (updateTupleOpt s xs a) (d ∪ tupleFinset xs) := by
  induction n with
  | zero => simpa [tupleFinset, updateTupleOpt] using hs
  | succ _ ih =>
    intro v
    change (Function.update (updateTupleOpt s (Fin.tail xs) (Fin.tail a))
      (xs 0) (some (a 0)) v).isSome ↔ _
    by_cases hv : v = xs 0
    · subst hv; simp [mem_tupleFinset_iff]
    · simp only [Function.update_of_ne hv, ih (Fin.tail xs) (Fin.tail a) v, Finset.mem_union,
        mem_tupleFinset_iff, Fin.exists_fin_succ, Fin.tail]
      exact ⟨fun h ↦ h.imp id fun ⟨i, hi⟩ ↦ Or.inr ⟨i, hi⟩,
        fun h ↦ h.imp id fun h' ↦ h'.elim (fun h0 ↦ absurd h0.symm hv) id⟩

lemma hasDom_updateTupleOpt_of_sdiff [DecidableEq V] {s : V → Option M} {d : Finset V}
    {n : ℕ} {xs : Fin n → V} (hxs : ∀ i, xs i ∈ d) (hs : HasDom s (d \ tupleFinset xs))
    (a : Fin n → M) : HasDom (updateTupleOpt s xs a) d := by
  simpa [Finset.sdiff_union_of_subset (tupleFinset_subset_of_forall hxs)] using
    hasDom_updateTupleOpt hs xs a

lemma restrictAssign_updateTupleOpt_sdiff [DecidableEq V] {s : V → Option M} {d : Finset V}
    {n : ℕ} {xs : Fin n → V} (hs : HasDom s (d \ tupleFinset xs)) (a : Fin n → M) :
    restrictAssign (updateTupleOpt s xs a) (d \ tupleFinset xs) = s := by
  ext v; by_cases hv : v ∈ d \ tupleFinset xs
  · simp [restrictAssign_apply, hv, updateTupleOpt,
      updateTuple_apply_of_notMem _ _ (Finset.mem_sdiff.mp hv).2]
  · simp [restrictAssign_apply, hv, Option.not_isSome_iff_eq_none.mp (mt (hs v).mp hv)]

lemma updateTupleOpt_eq_iff [DecidableEq V] {s s' : V → Option M} {d : Finset V}
    {n : ℕ} {xs : Fin n → V} (hinj : Function.Injective xs)
    (hs : HasDom s (d \ tupleFinset xs)) (hs' : HasDom s' (d \ tupleFinset xs))
    {a b : Fin n → M} :
    updateTupleOpt s xs a = updateTupleOpt s' xs b ↔ s = s' ∧ a = b := by
  refine ⟨fun heq ↦ ?_, fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ rfl⟩
  have hres := congrArg (fun f ↦ restrictAssign f (d \ tupleFinset xs)) heq
  rw [restrictAssign_updateTupleOpt_sdiff hs, restrictAssign_updateTupleOpt_sdiff hs'] at hres
  exact ⟨hres, funext fun i ↦ by
    simpa [updateTupleOpt, updateTuple_apply_of_inj _ hinj] using congrFun heq (xs i)⟩

lemma updateTupleOpt_restrictAssign_restore [DecidableEq V] {t : V → Option M} {d : Finset V}
    (ht : HasDom t d) {n : ℕ} {xs : Fin n → V} (hinj : Function.Injective xs)
    (hxs : ∀ i, xs i ∈ d) :
    ∃ a : Fin n → M, HasDom (restrictAssign t (d \ tupleFinset xs)) (d \ tupleFinset xs) ∧
      updateTupleOpt (restrictAssign t (d \ tupleFinset xs)) xs a = t := by
  have hex : ∀ i : Fin n, ∃ m : M, t (xs i) = some m :=
    fun i ↦ Option.isSome_iff_exists.mp ((ht (xs i)).mpr (hxs i))
  classical
  refine ⟨fun i ↦ Classical.choose (hex i),
    by simpa [Finset.inter_eq_right.mpr (Finset.sdiff_subset (s := d))] using
      hasDom_restrictAssign ht (d \ tupleFinset xs), funext fun v ↦ ?_⟩
  by_cases hv : v ∈ tupleFinset xs
  · obtain ⟨i, rfl⟩ := mem_tupleFinset_iff.mp hv
    rw [updateTupleOpt, updateTuple_apply_of_inj _ hinj]
    exact (Classical.choose_spec (hex i)).symm
  · rw [updateTupleOpt, updateTuple_apply_of_notMem _ _ hv, restrictAssign_apply]
    by_cases hvd : v ∈ d
    · simp [Finset.mem_sdiff, hvd, hv]
    · simp [Finset.mem_sdiff, hvd, Option.not_isSome_iff_eq_none.mp (mt (ht v).mp hvd)]

/-- The tuple fiber `Y_s(xs) ⊆ M^n` of a team `Y` over base assignment `s`. -/
@[expose] def DomTeam.fiberTuple [DecidableEq V] (Y : DomTeam V M) {n : ℕ}
    (xs : Fin n → V) (s : V → Option M) : Set (Fin n → M) :=
  { a : Fin n → M | ∃ t ∈ Y,
      restrictAssign t (Y.dom \ tupleFinset xs) = s ∧ ∀ i, t (xs i) = some (a i) }

lemma DomTeam.mem_fiberTuple_iff_of_inj [DecidableEq V] {Y : DomTeam V M} {n : ℕ}
    {xs : Fin n → V} (hinj : Function.Injective xs) (_hxs : ∀ i, xs i ∈ Y.dom)
    {s : V → Option M} (hs : HasDom s (Y.dom \ tupleFinset xs)) {a : Fin n → M} :
    a ∈ Y.fiberTuple xs s ↔ updateTupleOpt s xs a ∈ Y := by
  refine ⟨fun ⟨t, ht, hres, hval⟩ ↦ ?_, fun hm ↦
    ⟨updateTupleOpt s xs a, hm, restrictAssign_updateTupleOpt_sdiff hs a, fun i ↦ by
      simp [updateTupleOpt, updateTuple_apply_of_inj _ hinj]⟩⟩
  suffices hteq : t = updateTupleOpt s xs a from hteq ▸ ht
  funext v; by_cases hv : v ∈ tupleFinset xs
  · obtain ⟨i, rfl⟩ := mem_tupleFinset_iff.mp hv
    simp [updateTupleOpt, updateTuple_apply_of_inj _ hinj, hval i]
  · rw [updateTupleOpt, updateTuple_apply_of_notMem _ _ hv, ← hres, restrictAssign_apply]
    by_cases hvd : v ∈ Y.dom
    · simp [Finset.mem_sdiff, hvd, hv]
    · simp [Finset.mem_sdiff, hvd,
        Option.not_isSome_iff_eq_none.mp (mt (Y.mem_dom t ht v).mp hvd)]

/-- The generalized quantifier team operator `Q x̄ Y` (Definition `\label{gq}`, line 864). -/
@[expose] def DomTeam.teamGQ [DecidableEq V] {n : ℕ} (Q : GeneralizedQuantifier.{v} n)
    (xs : Fin n → V) (Y : DomTeam V M) : DomTeam V M where
  dom := Y.dom \ tupleFinset xs
  carrier := { s | HasDom s (Y.dom \ tupleFinset xs) ∧ Q.mem M (Y.fiberTuple xs s) }
  mem_dom _ h := h.1

@[simp] lemma DomTeam.teamGQ_dom [DecidableEq V] {n : ℕ} (Q : GeneralizedQuantifier.{v} n)
    (xs : Fin n → V) (Y : DomTeam V M) : (Y.teamGQ Q xs).dom = Y.dom \ tupleFinset xs := rfl
@[simp] lemma DomTeam.mem_teamGQ_iff [DecidableEq V] {n : ℕ} (Q : GeneralizedQuantifier.{v} n)
    (xs : Fin n → V) (Y : DomTeam V M) {s : V → Option M} :
    s ∈ Y.teamGQ Q xs ↔ HasDom s (Y.dom \ tupleFinset xs) ∧ Q.mem M (Y.fiberTuple xs s) := Iff.rfl

/-- Arity-increasing tuple multi-valued extension `X[F / xs]`. -/
@[expose] def DomTeam.extendRelTuple [DecidableEq V] {n : ℕ} (xs : Fin n → V)
    (F : (V → Option M) → Set (Fin n → M)) (X : DomTeam V M) : DomTeam V M where
  dom := X.dom ∪ tupleFinset xs
  carrier := { t | ∃ s ∈ X.carrier, ∃ a ∈ F s, t = updateTupleOpt s xs a }
  mem_dom _ := fun ⟨s, hs, a, _, h⟩ ↦ h ▸ hasDom_updateTupleOpt (X.mem_dom s hs) xs a

@[simp] lemma DomTeam.extendRelTuple_dom [DecidableEq V] {n : ℕ} (xs : Fin n → V)
    (F : (V → Option M) → Set (Fin n → M)) (X : DomTeam V M) :
    (X.extendRelTuple xs F).dom = X.dom ∪ tupleFinset xs := rfl
@[simp] lemma DomTeam.mem_extendRelTuple_iff [DecidableEq V] {n : ℕ} (xs : Fin n → V)
    (F : (V → Option M) → Set (Fin n → M)) (X : DomTeam V M) {t : V → Option M} :
    t ∈ X.extendRelTuple xs F ↔ ∃ s ∈ X, ∃ a ∈ F s, t = updateTupleOpt s xs a := Iff.rfl

private lemma teamGQ_unary_eq [DecidableEq V] (isAll : Bool) {x : V} {Y : DomTeam V M}
    (hx : x ∈ Y.dom) :
    Y.teamGQ (if isAll then GQ.forall else GQ.exists) ![x] =
      if isAll then Y.teamAll x else Y.teamEx x := by
  have hinj : Function.Injective (![x] : Fin 1 → V) := fun i j _ ↦ Subsingleton.elim i j
  have hxs : ∀ i : Fin 1, (![x] : Fin 1 → V) i ∈ Y.dom := fun i ↦ by rw [Fin.eq_zero i]; exact hx
  have hsd : Y.dom \ tupleFinset ![x] = Y.dom.erase x := by simp [Finset.sdiff_singleton_eq_erase]
  cases isAll <;> refine DomTeam.ext (by simp [Finset.sdiff_singleton_eq_erase]) fun s ↦ ?_
  · simp only [Bool.false_eq_true, ↓reduceIte, DomTeam.mem_teamGQ_iff,
      DomTeam.mem_teamEx_iff_of_mem hx, hsd]
    refine and_congr_right fun hd ↦ ?_
    have hd' : HasDom s (Y.dom \ tupleFinset ![x]) := hsd.symm ▸ hd
    simp only [GQ.mem_exists_iff, Set.Nonempty, DomTeam.mem_fiberTuple_iff_of_inj hinj hxs hd',
      updateTupleOpt_one]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, ha⟩, fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a, ha⟩⟩
  · simp only [↓reduceIte, DomTeam.mem_teamGQ_iff, DomTeam.mem_teamAll_iff_of_mem hx, hsd]
    refine and_congr_right fun hd ↦ ?_
    have hd' : HasDom s (Y.dom \ tupleFinset ![x]) := hsd.symm ▸ hd
    simp only [GQ.mem_forall_iff, Set.eq_univ_iff_forall,
      DomTeam.mem_fiberTuple_iff_of_inj hinj hxs hd', updateTupleOpt_one]
    exact ⟨fun h a ↦ h (fun _ ↦ a), fun h a ↦ h (a 0)⟩

lemma DomTeam.teamGQ_exists_eq_teamEx [DecidableEq V] {x : V} {Y : DomTeam V M}
    (hx : x ∈ Y.dom) : Y.teamGQ GQ.exists ![x] = Y.teamEx x := teamGQ_unary_eq false hx
lemma DomTeam.teamGQ_forall_eq_teamAll [DecidableEq V] {x : V} {Y : DomTeam V M}
    (hx : x ∈ Y.dom) : Y.teamGQ GQ.forall ![x] = Y.teamAll x := teamGQ_unary_eq true hx

lemma DomTeam.teamExList_of_disjoint [DecidableEq V] {ws : List V} {X : DomTeam V M}
    (hdisj : Disjoint X.dom ws.toFinset) : X.teamExList ws = X := by
  induction ws with
  | nil => rfl
  | cons _ _ ih =>
    rw [DomTeam.teamExList_cons, ih (hdisj.mono_right fun _ h ↦ by simp [h]),
      DomTeam.teamEx_of_notMem fun hm ↦ Finset.disjoint_left.mp hdisj hm (by simp)]

lemma DomTeam.teamExList_mono [DecidableEq V] {ws : List V} {X Y : DomTeam V M} (h : X ⊆ Y) :
    X.teamExList ws ⊆ Y.teamExList ws := by
  induction ws with | nil => exact h | cons _ _ ih => exact DomTeam.teamEx_mono ih

/-- Iterated quantifier team operator identity (`quantifiers_by_teams_arxiv.tex`, L963–965). -/
theorem DomTeam.teamGQ_iter [DecidableEq V] (Q₁ Q₂ : GeneralizedQuantifier.{v} 1)
    {x y : V} (hxy : x ≠ y) {Y : DomTeam V M} (hx : x ∈ Y.dom) (hy : y ∈ Y.dom) :
    (Y.teamGQ Q₂ ![y]).teamGQ Q₁ ![x] = Y.teamGQ (GQ.iter Q₁ Q₂) ![x, y] := by
  have h1 : Function.Injective (![x] : Fin 1 → V) := fun i j _ ↦ Subsingleton.elim i j
  have h2 : Function.Injective (![y] : Fin 1 → V) := fun i j _ ↦ Subsingleton.elim i j
  have h12 : Function.Injective (![x, y] : Fin 2 → V) := fun i j h ↦ by
    cases i using Fin.cases with
    | zero => cases j using Fin.cases with
      | zero => rfl | succ j' => rw [Fin.eq_zero j'] at h; exact absurd h hxy
    | succ i' => rw [Fin.eq_zero i'] at h; cases j using Fin.cases with
      | zero => exact absurd h.symm hxy | succ j' => rw [Fin.eq_zero i', Fin.eq_zero j']
  have hdEq : (Y.dom \ tupleFinset ![y]) \ tupleFinset ![x] = Y.dom \ tupleFinset ![x, y] := by
    ext v; simp [and_assoc, and_comm]
  have hxY' : ∀ i : Fin 1, (![x] : Fin 1 → V) i ∈ (Y.teamGQ Q₂ ![y]).dom := fun i ↦ by
    rw [Fin.eq_zero i]; simp [Finset.mem_sdiff, hx, hxy]
  have hyY : ∀ i : Fin 1, (![y] : Fin 1 → V) i ∈ Y.dom := fun i ↦ by rw [Fin.eq_zero i]; exact hy
  have hxyY : ∀ i : Fin 2, (![x, y] : Fin 2 → V) i ∈ Y.dom := fun i ↦ by
    cases i using Fin.cases with | zero => exact hx | succ j => rw [Fin.eq_zero j]; exact hy
  refine DomTeam.ext hdEq fun s ↦ ?_
  simp only [DomTeam.mem_teamGQ_iff, DomTeam.teamGQ_dom, hdEq]
  refine and_congr_right fun hdom ↦ iff_of_eq (congrArg (Q₁.mem M) ?_)
  have hd1 : HasDom s ((Y.teamGQ Q₂ ![y]).dom \ tupleFinset ![x]) := by
    change HasDom s ((Y.dom \ tupleFinset ![y]) \ tupleFinset ![x]); rwa [hdEq]
  ext a; simp only [Set.mem_ofPred_eq, DomTeam.mem_fiberTuple_iff_of_inj h1 hxY' hd1,
    updateTupleOpt_one, DomTeam.mem_teamGQ_iff]
  have hda : HasDom (Function.update s x (some (a 0))) (Y.dom \ tupleFinset ![y]) := fun v ↦ by
    by_cases hv : v = x <;> [ (subst hv; simp [Finset.mem_sdiff, hx, hxy]);
      simp [hdom v, Finset.mem_sdiff, hv] ]
  refine (and_iff_right hda).trans (iff_of_eq (congrArg (Q₂.mem M) ?_))
  ext b; simp only [Set.mem_ofPred_eq, DomTeam.mem_fiberTuple_iff_of_inj h2 hyY hda,
    DomTeam.mem_fiberTuple_iff_of_inj h12 hxyY hdom, updateTupleOpt_one]
  change Function.update (Function.update s x (some (a 0))) y (some (b 0)) ∈ Y ↔
    Function.update (Function.update s y (some (b 0))) x (some (a 0)) ∈ Y
  rw [Function.update_comm hxy.symm]

end TupleOps

/-! ## Section 3: Syntax and Semantics of `FO(Q)`, `mt(Q)`, and `D(Q)` -/

section SyntaxSemantics

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}

/-- First-order formulas extended with generalized quantifiers `Q_i` in negation normal form. -/
inductive FOQFormula (L : Language.{u, w}) {ι : Type uq} (arity : ι → ℕ) (V : Type u') :
    Type max u w uq u' where
  /-- Literal. -/ | lit (ℓ : Literal L V) : FOQFormula L arity V
  /-- Conjunction. -/ | and (φ ψ : FOQFormula L arity V) : FOQFormula L arity V
  /-- Disjunction. -/ | or (φ ψ : FOQFormula L arity V) : FOQFormula L arity V
  /-- Existential. -/ | ex (x : V) (φ : FOQFormula L arity V) : FOQFormula L arity V
  /-- Universal. -/ | all (x : V) (φ : FOQFormula L arity V) : FOQFormula L arity V
  /-- Generalized quantifier `Q_i x̄ φ`. -/ | gq (i : ι) (xs : Fin (arity i) → V)
      (φ : FOQFormula L arity V) : FOQFormula L arity V

/-- Free variables `fv(φ)` of an `FO(Q)` formula. -/
@[expose] def FOQFormula.fv [DecidableEq V] : FOQFormula L arity V → Finset V
  | .lit ℓ => ℓ.fv | .and φ ψ | .or φ ψ => φ.fv ∪ ψ.fv
  | .ex x φ | .all x φ => φ.fv.erase x | .gq _ xs φ => φ.fv \ tupleFinset xs

/-- Bound variables `bv(φ)` of an `FO(Q)` formula. -/
@[expose] def FOQFormula.bv [DecidableEq V] : FOQFormula L arity V → Finset V
  | .lit _ => ∅ | .and φ ψ | .or φ ψ => φ.bv ∪ ψ.bv
  | .ex x φ | .all x φ => insert x φ.bv | .gq _ xs φ => tupleFinset xs ∪ φ.bv

/-- No nested rebinding and injective tuple binders. -/
@[expose] def FOQFormula.NoNestedRebinding [DecidableEq V] : FOQFormula L arity V → Prop
  | .lit _ => True | .and φ ψ | .or φ ψ => φ.NoNestedRebinding ∧ ψ.NoNestedRebinding
  | .ex x φ | .all x φ => x ∉ φ.bv ∧ φ.NoNestedRebinding
  | .gq _ xs φ => Function.Injective xs ∧ Disjoint (tupleFinset xs) φ.bv ∧ φ.NoNestedRebinding

/-- Untangled `FO(Q)` formula: no nested rebinding and `fv(φ) ∩ bv(φ) = ∅`. -/
@[expose] def FOQFormula.Untangled [DecidableEq V] (φ : FOQFormula L arity V) : Prop :=
  φ.NoNestedRebinding ∧ Disjoint φ.fv φ.bv

/-- Standard Tarskian realization of an `FO(Q)` formula. -/
@[expose] def FOQFormula.Realize [L.Structure M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (s : V → M) :
    FOQFormula L arity V → Prop
  | .lit ℓ => ℓ.Realize s | .and φ ψ => φ.Realize Q s ∧ ψ.Realize Q s
  | .or φ ψ => φ.Realize Q s ∨ ψ.Realize Q s
  | .ex x φ => ∃ a : M, φ.Realize Q (Function.update s x a)
  | .all x φ => ∀ a : M, φ.Realize Q (Function.update s x a)
  | .gq i xs φ => (Q i).mem M { a : Fin (arity i) → M | φ.Realize Q (updateTuple s xs a) }

/-- Semantic denotation `⟦φ⟧_d^M` of an `FO(Q)` formula over domain `d`. -/
@[expose] noncomputable def FOQFormula.denot [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (φ : FOQFormula L arity V)
    (d : Finset V) : DomTeam V M where
  dom := d; carrier := { s | HasDom s d ∧ φ.Realize Q (toTotal s) }; mem_dom _ hs := hs.1

@[simp] lemma FOQFormula.denot_dom [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (φ : FOQFormula L arity V) (d : Finset V) :
    (φ.denot (M := M) Q d).dom = d := rfl
@[simp] lemma FOQFormula.mem_denot_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) {φ : FOQFormula L arity V} {d : Finset V}
    {s : V → Option M} :
    s ∈ φ.denot (M := M) Q d ↔ HasDom s d ∧ φ.Realize Q (toTotal s) := Iff.rfl

private lemma updateTuple_eq_of_mem [DecidableEq V] {α : Type*} (s s' : V → α) {n : ℕ}
    (xs : Fin n → V) (a : Fin n → α) {y : V} (hy : y ∈ tupleFinset xs) :
    updateTuple s xs a y = updateTuple s' xs a y := by
  induction n with
  | zero => simp [tupleFinset] at hy
  | succ _ ih =>
    by_cases hy0 : y = xs 0
    · subst hy0; simp [updateTuple]
    · simp only [updateTuple, Function.update_of_ne hy0]
      obtain ⟨j, hj⟩ := mem_tupleFinset_iff.mp hy
      exact Fin.cases (fun h0 ↦ absurd h0.symm hy0)
        (fun j' hj' ↦ ih _ (Fin.tail a) (mem_tupleFinset_iff.mpr ⟨j', hj'⟩)) j hj

theorem FOQFormula.realize_congr [L.Structure M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) {φ : FOQFormula L arity V} {s s' : V → M}
    (h : ∀ x ∈ φ.fv, s x = s' x) : φ.Realize Q s ↔ φ.Realize Q s' := by
  induction φ generalizing s s' with
  | lit _ => exact Literal.realize_congr h
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ fun _ hx ↦ h _ (Finset.mem_union_left _ hx))
      (ih₂ fun _ hx ↦ h _ (Finset.mem_union_right _ hx))
  | or _ _ ih₁ ih₂ =>
    exact or_congr (ih₁ fun _ hx ↦ h _ (Finset.mem_union_left _ hx))
      (ih₂ fun _ hx ↦ h _ (Finset.mem_union_right _ hx))
  | ex x _ ih =>
    exact exists_congr fun _ ↦ ih fun y hy ↦ by
      by_cases hyx : y = x <;> [ (subst hyx; simp);
        simpa [Function.update_of_ne hyx] using h y (Finset.mem_erase.mpr ⟨hyx, hy⟩) ]
  | all x _ ih =>
    exact forall_congr' fun _ ↦ ih fun y hy ↦ by
      by_cases hyx : y = x <;> [ (subst hyx; simp);
        simpa [Function.update_of_ne hyx] using h y (Finset.mem_erase.mpr ⟨hyx, hy⟩) ]
  | gq i xs φ ih =>
    have hset : { a : Fin (arity i) → M | φ.Realize Q (updateTuple s xs a) } =
        { a : Fin (arity i) → M | φ.Realize Q (updateTuple s' xs a) } := by
      ext a; simp only [Set.mem_ofPred_eq]; refine ih fun y hy ↦ ?_
      by_cases hyv : y ∈ tupleFinset xs
      · exact updateTuple_eq_of_mem s s' xs a hyv
      · rw [updateTuple_apply_of_notMem _ _ hyv, updateTuple_apply_of_notMem _ _ hyv]
        exact h y (Finset.mem_sdiff.mpr ⟨hy, hyv⟩)
    simp only [FOQFormula.Realize, hset]

/-- Maximal team logic formulas extended with generalized quantifiers `mt(Q)`. -/
inductive MtQFormula (L : Language.{u, w}) {ι : Type uq} (arity : ι → ℕ)
    (V : Type u') : Type max u w uq u' where
  /-- Literal. -/ | lit (ℓ : Literal L V) : MtQFormula L arity V
  /-- Internal conjunction `⩟`. -/ | and (φ ψ : MtQFormula L arity V) : MtQFormula L arity V
  /-- Internal disjunction `⩣`. -/ | or (φ ψ : MtQFormula L arity V) : MtQFormula L arity V
  /-- External conjunction `∧`. -/ | extAnd (φ ψ : MtQFormula L arity V) : MtQFormula L arity V
  /-- External disjunction `∨`. -/ | extOr (φ ψ : MtQFormula L arity V) : MtQFormula L arity V
  /-- Existential `∃ x φ`. -/ | ex (x : V) (φ : MtQFormula L arity V) : MtQFormula L arity V
  /-- Universal `∀ x φ`. -/ | all (x : V) (φ : MtQFormula L arity V) : MtQFormula L arity V
  /-- Generalized quantifier `Q_i x̄ φ`. -/ | gq (i : ι) (xs : Fin (arity i) → V)
      (φ : MtQFormula L arity V) : MtQFormula L arity V

/-- Free variables `fv(φ)` of an `mt(Q)` formula. -/
@[expose] def MtQFormula.fv [DecidableEq V] : MtQFormula L arity V → Finset V
  | .lit ℓ => ℓ.fv | .and φ ψ | .or φ ψ | .extAnd φ ψ | .extOr φ ψ => φ.fv ∪ ψ.fv
  | .ex x φ | .all x φ => φ.fv.erase x | .gq _ xs φ => φ.fv \ tupleFinset xs

/-- Embedding of `FOQFormula` into `MtQFormula`. -/
@[expose] def MtQFormula.ofFOQFormula : FOQFormula L arity V → MtQFormula L arity V
  | .lit ℓ => .lit ℓ | .and φ ψ => .and (ofFOQFormula φ) (ofFOQFormula ψ)
  | .or φ ψ => .or (ofFOQFormula φ) (ofFOQFormula ψ) | .ex x φ => .ex x (ofFOQFormula φ)
  | .all x φ => .all x (ofFOQFormula φ) | .gq i xs φ => .gq i xs (ofFOQFormula φ)

/-- Embedding of `MtFormula` into `MtQFormula`. -/
@[expose] def MtQFormula.ofMtFormula : MtFormula L V → MtQFormula L arity V
  | .lit ℓ => .lit ℓ | .and φ ψ => .and (ofMtFormula φ) (ofMtFormula ψ)
  | .or φ ψ => .or (ofMtFormula φ) (ofMtFormula ψ)
  | .extAnd φ ψ => .extAnd (ofMtFormula φ) (ofMtFormula ψ)
  | .extOr φ ψ => .extOr (ofMtFormula φ) (ofMtFormula ψ)
  | .ex x φ => .ex x (ofMtFormula φ) | .all x φ => .all x (ofMtFormula φ)

/-- Satisfaction relation `M, X ⊨_mt φ` for `mt(Q)` (Definition `\label{gq}`, lines 858–865). -/
@[expose] def MtQModels [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (X : DomTeam V M) :
    MtQFormula L arity V → Prop
  | .lit ℓ => ∀ s, HasDom s X.dom → (s ∈ X ↔ ℓ.Realize (toTotal s))
  | .and φ ψ => ∃ Y Z : DomTeam V M, X.IsInter Y Z ∧ MtQModels Q Y φ ∧ MtQModels Q Z ψ
  | .or φ ψ => ∃ Y Z : DomTeam V M, X.IsUnion Y Z ∧ MtQModels Q Y φ ∧ MtQModels Q Z ψ
  | .extAnd φ ψ => MtQModels Q X φ ∧ MtQModels Q X ψ
  | .extOr φ ψ => MtQModels Q X φ ∨ MtQModels Q X ψ
  | .ex x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamEx x = X.teamEx x ∧ MtQModels Q Y φ
  | .all x φ => ∃ Y : DomTeam V M, x ∈ Y.dom ∧ Y.teamAll x = X.teamEx x ∧ MtQModels Q Y φ
  | .gq i xs φ => ∃ Y : DomTeam V M,
      (∀ j, xs j ∈ Y.dom) ∧ Y.teamGQ (Q i) xs = X.teamExList (tupleList xs) ∧ MtQModels Q Y φ

/-- Sentence satisfaction `M ⊨_mt σ` for `mt(Q)`. -/
@[expose] def MtQModelsSentence [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (σ : MtQFormula L arity V) : Prop :=
  MtQModels Q (DomTeam.singletonEmpty : DomTeam V M) σ

lemma mtQModels_ofMtFormula_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (X : DomTeam V M) (φ : MtFormula L V) :
    MtQModels Q X (.ofMtFormula φ) ↔ MtModels X φ := by
  induction φ generalizing X with
  | lit _ => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ =>
    exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl (and_congr (ih₁ _) (ih₂ _))
  | extAnd _ _ ih₁ ih₂ => exact and_congr (ih₁ _) (ih₂ _)
  | extOr _ _ ih₁ ih₂ => exact or_congr (ih₁ _) (ih₂ _)
  | ex _ _ ih | all _ _ ih =>
    exact exists_congr fun _ ↦ and_congr Iff.rfl (and_congr Iff.rfl (ih _))

/-- Dependence logic formulas extended with generalized quantifiers `D(Q)`. -/
inductive DQFormula (L : Language.{u, w}) {ι : Type uq} (arity : ι → ℕ)
    (V : Type u') : Type max u w uq u' where
  /-- Literal. -/ | lit (ℓ : Literal L V) : DQFormula L arity V
  /-- Dependence atom `D(t₁, ..., tₖ, t)`. -/ | depAtom {k : ℕ} (ts : Fin k → L.Term V)
      (t : L.Term V) : DQFormula L arity V
  /-- Conjunction `φ ∧ ψ`. -/ | and (φ ψ : DQFormula L arity V) : DQFormula L arity V
  /-- Disjunction `φ ∨ ψ`. -/ | or (φ ψ : DQFormula L arity V) : DQFormula L arity V
  /-- Existential `∃ x φ`. -/ | ex (x : V) (φ : DQFormula L arity V) : DQFormula L arity V
  /-- Universal `∀ x φ`. -/ | all (x : V) (φ : DQFormula L arity V) : DQFormula L arity V
  /-- Generalized quantifier `Q_i x̄ φ`. -/ | gq (i : ι) (xs : Fin (arity i) → V)
      (φ : DQFormula L arity V) : DQFormula L arity V

/-- Free variables `fv(φ)` of a `D(Q)` formula. -/
@[expose] def DQFormula.fv [DecidableEq V] : DQFormula L arity V → Finset V
  | .lit ℓ => ℓ.fv
  | .depAtom ts t => (Finset.univ.biUnion fun i ↦ (ts i).varFinset) ∪ t.varFinset
  | .and φ ψ | .or φ ψ => φ.fv ∪ ψ.fv
  | .ex x φ | .all x φ => φ.fv.erase x | .gq _ xs φ => φ.fv \ tupleFinset xs

/-- Embedding of `DepFormula` into `DQFormula`. -/
@[expose] def DQFormula.ofDepFormula : DepFormula L V → DQFormula L arity V
  | .lit ℓ => .lit ℓ | .depAtom ts t => .depAtom ts t
  | .and φ ψ => .and (ofDepFormula φ) (ofDepFormula ψ)
  | .or φ ψ => .or (ofDepFormula φ) (ofDepFormula ψ)
  | .ex x φ => .ex x (ofDepFormula φ) | .all x φ => .all x (ofDepFormula φ)

/-- Satisfaction relation `M, X ⊨_d φ` for `D(Q)` (lines 903–905). -/
@[expose] def DQModels [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (X : DomTeam V M) :
    DQFormula L arity V → Prop
  | .lit ℓ => ∀ s ∈ X, ℓ.Realize (toTotal s)
  | .depAtom ts t =>
      ∀ s ∈ X, ∀ s' ∈ X,
        (∀ k, (ts k).realize (toTotal s) = (ts k).realize (toTotal s')) →
          t.realize (toTotal s) = t.realize (toTotal s')
  | .and φ ψ => DQModels Q X φ ∧ DQModels Q X ψ
  | .or φ ψ => ∃ Y Z : DomTeam V M, X.IsUnion Y Z ∧ DQModels Q Y φ ∧ DQModels Q Z ψ
  | .ex x φ => ∃ f : (V → Option M) → M, DQModels Q (X.extendFun x f) φ
  | .all x φ => DQModels Q (X.extendUniv x) φ
  | .gq i xs φ => ∃ F : (V → Option M) → Set (Fin (arity i) → M),
      (∀ s ∈ X.teamExList (tupleList xs), (Q i).mem M (F s)) ∧
      DQModels Q ((X.teamExList (tupleList xs)).extendRelTuple xs F) φ

/-- Sentence satisfaction `M ⊨_d σ` for `D(Q)`. -/
@[expose] def DQModelsSentence [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (σ : DQFormula L arity V) : Prop :=
  DQModels Q (DomTeam.singletonEmpty : DomTeam V M) σ

lemma dqModels_ofDepFormula_iff [L.Structure M] [Nonempty M] [DecidableEq V]
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)) (X : DomTeam V M) (φ : DepFormula L V) :
    DQModels Q X (.ofDepFormula φ) ↔ DepModels X φ := by
  induction φ generalizing X with
  | lit _ | depAtom _ _ => rfl
  | and _ _ ih₁ ih₂ => rw [DQFormula.ofDepFormula, DQModels, depModels_and_iff, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    exact exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr Iff.rfl (and_congr (ih₁ _) (ih₂ _))
  | ex _ _ ih =>
    rw [DQFormula.ofDepFormula, DQModels, depModels_ex_iff]; exact exists_congr fun _ ↦ ih _
  | all _ _ ih => rw [DQFormula.ofDepFormula, DQModels, depModels_all_iff]; exact ih _

/-- Downward closure of `DQModels`. -/
theorem DQModels.anti [L.Structure M] [Nonempty M] [DecidableEq V]
    {Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i)}
    {X X' : DomTeam V M} {φ : DQFormula L arity V}
    (h : DQModels Q X φ) (hsub : X' ⊆ X) : DQModels Q X' φ := by
  induction φ generalizing X X' with
  | lit _ => exact fun s hs ↦ h s (hsub.2 s hs)
  | depAtom _ _ => exact fun s hs s' hs' heq ↦ h s (hsub.2 s hs) s' (hsub.2 s' hs') heq
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hsub, ih₂ h.2 hsub⟩
  | or _ _ ih₁ ih₂ =>
    rcases h with ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
    refine ⟨DomTeam.inter Y X' (hYd.trans hsub.1.symm),
      DomTeam.inter Z X' (hZd.trans hsub.1.symm),
      ⟨by simp [hYd, hsub.1], by simp [hZd, hsub.1], fun s ↦
        ⟨fun hs ↦ ((hYZ s).mp (hsub.2 s hs)).imp (⟨·, hs⟩) (⟨·, hs⟩),
         fun hs ↦ hs.elim And.right And.right⟩⟩,
      ih₁ hY ⟨rfl, fun _ hs ↦ hs.1⟩, ih₂ hZ ⟨rfl, fun _ hs ↦ hs.1⟩⟩
  | ex _ _ ih =>
    rcases h with ⟨f, hf⟩
    exact ⟨f, ih hf ⟨by simp [hsub.1], by rintro _ ⟨s, hs, rfl⟩; exact ⟨s, hsub.2 s hs, rfl⟩⟩⟩
  | all _ _ ih =>
    exact ih h ⟨by simp [hsub.1], by rintro _ ⟨s, hs, a, rfl⟩; exact ⟨s, hsub.2 s hs, a, rfl⟩⟩
  | gq _ xs _ ih =>
    rcases h with ⟨F, hFQ, hmod⟩
    have hexSub := DomTeam.teamExList_mono (ws := tupleList xs) hsub
    refine ⟨F, fun s hs ↦ hFQ s (hexSub.2 s hs), ih hmod ⟨?_, ?_⟩⟩
    · simp only [DomTeam.extendRelTuple_dom]; exact congrArg (· ∪ tupleFinset xs) hexSub.1
    · rintro _ ⟨s, hs, a, ha, rfl⟩; exact ⟨s, hexSub.2 s hs, a, ha, rfl⟩

end SyntaxSemantics

/-! ## Section 4: Core Characterizations, Conservativity, and Iteration -/

section CoreTheorems

variable {L : Language.{u, w}} {ι : Type uq} {arity : ι → ℕ} {V : Type u'} {M : Type v}
variable [L.Structure M] [Nonempty M] [DecidableEq V]

omit [Nonempty M] in
private lemma fiberTuple_extendRelTuple_eq {n : ℕ} {xs : Fin n → V}
    (hinj : Function.Injective xs) {B : DomTeam V M} (hdisj : Disjoint B.dom (tupleFinset xs))
    (F : (V → Option M) → Set (Fin n → M)) {s : V → Option M} (hs : HasDom s B.dom) :
    (s ∈ B → (B.extendRelTuple xs F).fiberTuple xs s = F s) ∧
    (s ∉ B → (B.extendRelTuple xs F).fiberTuple xs s = ∅) := by
  have hxs : ∀ i, xs i ∈ (B.extendRelTuple xs F).dom := fun i ↦ by simp [mem_tupleFinset_iff]
  have hsd : (B.extendRelTuple xs F).dom \ tupleFinset xs = B.dom := by
    simpa [DomTeam.extendRelTuple_dom] using Finset.union_sdiff_cancel_right hdisj
  have hdom : HasDom s ((B.extendRelTuple xs F).dom \ tupleFinset xs) := hsd.symm ▸ hs
  refine ⟨fun hsB ↦ ?_, fun hsB ↦ ?_⟩ <;> ext a <;>
    rw [DomTeam.mem_fiberTuple_iff_of_inj hinj hxs hdom, DomTeam.mem_extendRelTuple_iff]
  · refine ⟨fun ⟨_, _, _, ha', heq⟩ ↦ ?_, fun ha ↦ ⟨s, hsB, a, ha, rfl⟩⟩
    have h := (updateTupleOpt_eq_iff hinj hdom (hsd.symm ▸ B.mem_dom _ ‹_›)).mp heq
    exact h.2 ▸ h.1 ▸ ha'
  · simp only [Set.mem_empty_iff_false, iff_false]; rintro ⟨_, hs', _, _, heq⟩
    exact hsB ((updateTupleOpt_eq_iff hinj hdom (hsd.symm ▸ B.mem_dom _ hs')).mp heq |>.1 ▸ hs')

/-- Repaired Lemma (`quantifiers_by_teams_arxiv.tex`, lines 871–875). -/
theorem mtQModels_gq_iff_full (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (X : DomTeam V M) (i : ι) {xs : Fin (arity i) → V} (hinj : Function.Injective xs)
    (φ : MtQFormula L arity V) :
    MtQModels Q X (.gq i xs φ) ↔
      ∃ F : (V → Option M) → Set (Fin (arity i) → M),
        (∀ s ∈ (DomTeam.full (X.dom \ tupleFinset xs) : DomTeam V M),
          (Q i).mem M (F s) ↔ s ∈ X.teamExList (tupleList xs)) ∧
        MtQModels Q
          ((DomTeam.full (X.dom \ tupleFinset xs) : DomTeam V M).extendRelTuple xs F) φ := by
  have hexDom : (X.teamExList (tupleList xs)).dom = X.dom \ tupleFinset xs := by
    rw [DomTeam.teamExList_dom_eq, tupleList_toFinset]
  constructor
  · rintro ⟨Y, hxsY, hYeq, hY⟩
    have hYsd : Y.dom \ tupleFinset xs = X.dom \ tupleFinset xs := by
      have h1 := congrArg DomTeam.dom hYeq; rwa [DomTeam.teamGQ_dom, hexDom] at h1
    have hYdom : Y.dom = (X.dom \ tupleFinset xs) ∪ tupleFinset xs := by
      rw [← hYsd]; exact (Finset.sdiff_union_of_subset (tupleFinset_subset_of_forall hxsY)).symm
    let F := fun s ↦ Y.fiberTuple xs s
    have hZeq :
        (DomTeam.full (X.dom \ tupleFinset xs) : DomTeam V M).extendRelTuple xs F = Y := by
      refine DomTeam.ext (by simp [hYdom]) fun t ↦ ?_
      simp only [DomTeam.mem_extendRelTuple_iff, DomTeam.mem_full_iff]
      refine ⟨fun ⟨_, hs, _, ha, h⟩ ↦
          h ▸ (DomTeam.mem_fiberTuple_iff_of_inj hinj hxsY (hYsd.symm ▸ hs)).mp ha,
        fun ht ↦ ?_⟩
      obtain ⟨a, hres, ha⟩ := updateTupleOpt_restrictAssign_restore (Y.mem_dom t ht) hinj hxsY
      exact ⟨_, hYsd ▸ hres, a,
        (DomTeam.mem_fiberTuple_iff_of_inj hinj hxsY hres).mpr (ha.symm ▸ ht), ha.symm⟩
    refine ⟨F, fun s hs ↦ ?_, hZeq ▸ hY⟩
    rw [← hYeq, DomTeam.mem_teamGQ_iff]; exact ⟨fun hq ↦ ⟨hYsd.symm ▸ hs, hq⟩, fun h ↦ h.2⟩
  · rintro ⟨F, hFQ, hmod⟩; let B : DomTeam V M := DomTeam.full (X.dom \ tupleFinset xs)
    have hdisj : Disjoint B.dom (tupleFinset xs) := Finset.sdiff_disjoint
    refine ⟨B.extendRelTuple xs F, fun j ↦ by simp [B, mem_tupleFinset_iff], ?_, hmod⟩
    have hsd : (B.extendRelTuple xs F).dom \ tupleFinset xs = X.dom \ tupleFinset xs := by
      simp [B, DomTeam.extendRelTuple_dom]
    refine DomTeam.ext (by rw [DomTeam.teamGQ_dom, hsd, hexDom]) fun s ↦ ?_
    rw [DomTeam.mem_teamGQ_iff, hsd]
    exact ⟨fun ⟨hds, hQ⟩ ↦
        (hFQ s hds).mp ((fiberTuple_extendRelTuple_eq hinj hdisj F hds).1 hds ▸ hQ),
      fun hs ↦ let hds : HasDom s (X.dom \ tupleFinset xs) :=
        hexDom ▸ (X.teamExList (tupleList xs)).mem_dom s hs
        ⟨hds, (fiberTuple_extendRelTuple_eq hinj hdisj F hds).1 hds ▸ (hFQ s hds).mpr hs⟩⟩

private lemma teamQuant_denot_foq (isAll : Bool)
    (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    {φ : FOQFormula L arity V} {d : Finset V} (hfv : φ.fv ⊆ d) (x : V) :
    (if isAll then (φ.denot (M := M) Q d).teamAll x else (φ.denot (M := M) Q d).teamEx x) =
      (if isAll then FOQFormula.all x φ else FOQFormula.ex x φ).denot (M := M) Q (d.erase x) := by
  have hup : ∀ {s : V → Option M} (hx : x ∈ d) (hd : HasDom s (d.erase x)) (a : M),
      HasDom (Function.update s x (some a)) d := fun hx hd a v ↦ by
    by_cases hv : v = x <;> [ (subst hv; simp [hx]); simp [hd v, Finset.mem_erase, hv] ]
  have hcon : ∀ (hfx : x ∉ φ.fv) (s : V → M) (a : M),
      φ.Realize Q s ↔ φ.Realize Q (Function.update s x a) := fun hfx s a ↦
    FOQFormula.realize_congr Q fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hfx (h ▸ hy); simp [Function.update_of_ne hyx]
  by_cases hx : x ∈ d <;> cases isAll <;> refine DomTeam.ext (by simp) fun s ↦ ?_
  · simp only [Bool.false_eq_true, ↓reduceIte, DomTeam.mem_teamEx_iff_of_mem
      (show x ∈ (φ.denot (M := M) Q d).dom from hx), FOQFormula.denot_dom,
      FOQFormula.mem_denot_iff, FOQFormula.Realize, toTotal_update]
    exact ⟨fun ⟨hd, a, _, hr⟩ ↦ ⟨hd, a, hr⟩, fun ⟨hd, a, hr⟩ ↦ ⟨hd, a, hup hx hd a, hr⟩⟩
  · simp only [↓reduceIte, DomTeam.mem_teamAll_iff_of_mem
      (show x ∈ (φ.denot (M := M) Q d).dom from hx), FOQFormula.denot_dom,
      FOQFormula.mem_denot_iff, FOQFormula.Realize, toTotal_update]
    exact ⟨fun ⟨hd, ha⟩ ↦ ⟨hd, fun a ↦ (ha a).2⟩,
      fun ⟨hd, ha⟩ ↦ ⟨hd, fun a ↦ ⟨hup hx hd a, ha a⟩⟩⟩
  · have hfx : x ∉ φ.fv := fun hm ↦ hx (hfv hm)
    simp only [Bool.false_eq_true, ↓reduceIte, Finset.erase_eq_self.mpr hx,
      DomTeam.teamEx_of_notMem (by simpa using hx : x ∉ (φ.denot (M := M) Q d).dom),
      FOQFormula.mem_denot_iff, FOQFormula.Realize]
    exact and_congr Iff.rfl
      ⟨fun h ↦ ⟨Classical.arbitrary M, (hcon hfx _ _).mp h⟩, fun ⟨_, ha⟩ ↦ (hcon hfx _ _).mpr ha⟩
  · have hfx : x ∉ φ.fv := fun hm ↦ hx (hfv hm)
    simp only [↓reduceIte, Finset.erase_eq_self.mpr hx,
      DomTeam.teamAll_of_notMem (by simpa using hx : x ∉ (φ.denot (M := M) Q d).dom),
      FOQFormula.mem_denot_iff, FOQFormula.Realize]
    exact and_congr Iff.rfl
      ⟨fun h _ ↦ (hcon hfx _ _).mp h, fun h ↦ (hcon hfx _ (Classical.arbitrary M)).mpr (h _)⟩

/-- Commutativity of `teamGQ` with `FOQFormula.denot`. -/
theorem teamGQ_denot (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    {φ : FOQFormula L arity V} {d : Finset V} (i : ι) {xs : Fin (arity i) → V}
    (hinj : Function.Injective xs) (hxs : ∀ j, xs j ∈ d) :
    (φ.denot (M := M) Q d).teamGQ (Q i) xs =
      (FOQFormula.gq i xs φ).denot (M := M) Q (d \ tupleFinset xs) := by
  refine DomTeam.ext rfl fun s ↦ ?_
  simp only [DomTeam.mem_teamGQ_iff, FOQFormula.denot_dom, FOQFormula.mem_denot_iff,
    FOQFormula.Realize]
  refine and_congr_right fun hdom ↦ iff_of_eq (congrArg ((Q i).mem M) (by
    ext a; rw [DomTeam.mem_fiberTuple_iff_of_inj hinj hxs hdom, FOQFormula.mem_denot_iff,
      toTotal_updateTupleOpt]
    exact and_iff_right (hasDom_updateTupleOpt_of_sdiff hxs hdom a)))

/-- Proposition `\label{prop:cons}` (`quantifiers_by_teams_arxiv.tex`, lines 881–896). -/
theorem mtQModels_ofFOQFormula_iff (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    {φ : FOQFormula L arity V} {X : DomTeam V M} (hunt : φ.Untangled)
    (hdisj : Disjoint X.dom φ.bv) (hfv : φ.fv ⊆ X.dom) :
    MtQModels Q X (.ofFOQFormula φ) ↔ X = φ.denot (M := M) Q X.dom := by
  induction φ generalizing X with
  | lit ℓ =>
    simp only [MtQFormula.ofFOQFormula, MtQModels]
    exact ⟨fun h ↦ DomTeam.ext rfl fun s ↦
        ⟨fun hs ↦ ⟨X.mem_dom s hs, (h s (X.mem_dom s hs)).mp hs⟩, fun ⟨hd, hr⟩ ↦ (h s hd).mpr hr⟩,
      fun h s hs ↦ by rw [show s ∈ X ↔ s ∈ (FOQFormula.lit ℓ).denot (M := M) Q X.dom by rw [← h],
        FOQFormula.mem_denot_iff]; exact ⟨fun h' ↦ h'.2, fun h' ↦ ⟨hs, h'⟩⟩⟩
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
    have h₁ : ∀ {Y : DomTeam V M}, Y.dom = X.dom → (MtQModels Q Y (.ofFOQFormula φ) ↔
        Y = φ.denot (M := M) Q Y.dom) := fun hYd ↦
      @ih₁ _ ⟨hunt.1.1, hunt.2.mono Finset.subset_union_left Finset.subset_union_left⟩
        (hYd ▸ hdisj.mono_right Finset.subset_union_left)
        (hYd ▸ Finset.Subset.trans Finset.subset_union_left hfv)
    have h₂ : ∀ {Z : DomTeam V M}, Z.dom = X.dom → (MtQModels Q Z (.ofFOQFormula ψ) ↔
        Z = ψ.denot (M := M) Q Z.dom) := fun hZd ↦
      @ih₂ _ ⟨hunt.1.2, hunt.2.mono Finset.subset_union_right Finset.subset_union_right⟩
        (hZd ▸ hdisj.mono_right Finset.subset_union_right)
        (hZd ▸ Finset.Subset.trans Finset.subset_union_right hfv)
    simp only [MtQFormula.ofFOQFormula, MtQModels]; constructor
    · rintro ⟨Y, Z, ⟨hYd, hZd, hYZ⟩, hY, hZ⟩
      refine DomTeam.ext rfl fun s ↦ ?_
      rw [hYZ, (h₁ hYd).mp hY, (h₂ hZd).mp hZ, hYd, hZd]; simp [FOQFormula.Realize]; tauto
    · intro hX; refine ⟨φ.denot Q X.dom, ψ.denot Q X.dom, ⟨rfl, rfl, fun s ↦ ?_⟩,
        (@h₁ (φ.denot Q X.dom) rfl).mpr rfl, (@h₂ (ψ.denot Q X.dom) rfl).mpr rfl⟩
      rw [hX]; simp [FOQFormula.Realize]; tauto
  | ex x φ ih | all x φ ih =>
    have hφu : φ.Untangled := ⟨hunt.1.2, Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      Finset.disjoint_left.mp hunt.2 (Finset.mem_erase.mpr ⟨fun h ↦ hunt.1.1 (h ▸ hv₂), hv₁⟩)
        (Finset.mem_insert_of_mem hv₂)⟩
    have hφd : Disjoint (insert x X.dom) φ.bv :=
      Finset.disjoint_insert_left.mpr ⟨hunt.1.1, hdisj.mono_right (Finset.subset_insert _ _)⟩
    have hφf : φ.fv ⊆ insert x X.dom := fun v hv ↦ by
      by_cases hvx : v = x <;> [simp [hvx];
        exact Finset.mem_insert_of_mem (hfv (Finset.mem_erase.mpr ⟨hvx, hv⟩))]
    have hxX : x ∉ X.dom := fun h ↦ Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self _ _)
    simp only [MtQFormula.ofFOQFormula, MtQModels, DomTeam.teamEx_of_notMem hxX]; constructor
    · rintro ⟨Y, hxY, hYeq, hY⟩
      have hYd : Y.dom = insert x X.dom := by
        have hdom := congrArg DomTeam.dom hYeq
        simp only [DomTeam.teamEx_dom, DomTeam.teamAll_dom] at hdom
        rw [← hdom, Finset.insert_erase hxY]
      have hYe := (ih hφu (hYd ▸ hφd) (hYd ▸ hφf)).mp hY
      first
      | (have hd := teamQuant_denot_foq (M := M) false Q hφf x
         simp only [Bool.false_eq_true, ↓reduceIte] at hd
         rw [← hYeq, hYe, hYd, hd, Finset.erase_insert hxX]; rfl)
      | (have hd := teamQuant_denot_foq (M := M) true Q hφf x
         simp only [↓reduceIte] at hd
         rw [← hYeq, hYe, hYd, hd, Finset.erase_insert hxX]; rfl)
    · intro hX; refine ⟨φ.denot Q (insert x X.dom), by simp, ?_,
        (ih (X := φ.denot (M := M) Q (insert x X.dom)) hφu hφd hφf).mpr rfl⟩
      first
      | (have hd := teamQuant_denot_foq (M := M) false Q hφf x
         simp only [Bool.false_eq_true, ↓reduceIte] at hd; rw [hd, Finset.erase_insert hxX, ← hX])
      | (have hd := teamQuant_denot_foq (M := M) true Q hφf x
         simp only [↓reduceIte] at hd; rw [hd, Finset.erase_insert hxX, ← hX])
  | gq i xs φ ih =>
    rcases hunt with ⟨⟨hinj, hdisj_xs_bv, hnr⟩, hfv_bv⟩
    have hdisj_X_xs := hdisj.mono_right Finset.subset_union_left
    have hφu : φ.Untangled := ⟨hnr, Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      Finset.disjoint_left.mp hfv_bv (Finset.mem_sdiff.mpr ⟨hv₁, fun h ↦
        Finset.disjoint_left.mp hdisj_xs_bv h hv₂⟩) (Finset.mem_union_right _ hv₂)⟩
    have hφd : Disjoint (X.dom ∪ tupleFinset xs) φ.bv :=
      Finset.disjoint_union_left.mpr ⟨hdisj.mono_right Finset.subset_union_right, hdisj_xs_bv⟩
    have hφf : φ.fv ⊆ X.dom ∪ tupleFinset xs := fun v hv ↦ by
      by_cases hvs : v ∈ tupleFinset xs <;>
        [exact Finset.mem_union_right _ hvs;
         exact Finset.mem_union_left _ (hfv (Finset.mem_sdiff.mpr ⟨hv, hvs⟩))]
    simp only [MtQFormula.ofFOQFormula, MtQModels]
    rw [DomTeam.teamExList_of_disjoint (by simpa [tupleList_toFinset] using hdisj_X_xs)]
    have hxsU : ∀ j, xs j ∈ X.dom ∪ tupleFinset xs :=
      fun j ↦ Finset.mem_union_right _ (mem_tupleFinset_iff.mpr ⟨j, rfl⟩)
    constructor
    · rintro ⟨Y, hxsY, hYeq, hY⟩
      have hYd : Y.dom = X.dom ∪ tupleFinset xs := by
        have hsd : Y.dom \ tupleFinset xs = X.dom := by
          simpa [DomTeam.teamGQ_dom] using congrArg DomTeam.dom hYeq
        rw [← hsd, Finset.sdiff_union_of_subset (tupleFinset_subset_of_forall hxsY)]
      rw [← hYeq, (ih hφu (hYd ▸ hφd) (hYd ▸ hφf)).mp hY, hYd, teamGQ_denot Q i hinj hxsU,
        Finset.union_sdiff_cancel_right hdisj_X_xs]; rfl
    · intro hX
      refine ⟨φ.denot Q (X.dom ∪ tupleFinset xs), hxsU, ?_,
        (ih (X := φ.denot Q (X.dom ∪ tupleFinset xs)) hφu hφd hφf).mpr rfl⟩
      rw [teamGQ_denot Q i hinj hxsU, Finset.union_sdiff_cancel_right hdisj_X_xs, ← hX]

/-- Repaired Lemma (`quantifiers_by_teams_arxiv.tex`, lines 907–922). -/
theorem dqModels_gq_iff_of_not_mem_empty (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (X : DomTeam V M) (i : ι) {xs : Fin (arity i) → V} (hinj : Function.Injective xs)
    (hempty : ¬ (Q i).mem M ∅) (φ : DQFormula L arity V) :
    DQModels Q X (.gq i xs φ) ↔
      ∃ Y : DomTeam V M,
        (∀ j, xs j ∈ Y.dom) ∧ Y.teamGQ (Q i) xs = X.teamExList (tupleList xs) ∧
        DQModels Q Y φ := by
  have hexDom : (X.teamExList (tupleList xs)).dom = X.dom \ tupleFinset xs := by
    rw [DomTeam.teamExList_dom_eq, tupleList_toFinset]
  classical
  constructor
  · rintro ⟨F, hFQ, hmod⟩; let B := X.teamExList (tupleList xs)
    have hdisj : Disjoint B.dom (tupleFinset xs) := by rw [hexDom]; exact Finset.sdiff_disjoint
    refine ⟨B.extendRelTuple xs F, fun j ↦ by simp [mem_tupleFinset_iff], ?_, hmod⟩
    have hsd : (B.extendRelTuple xs F).dom \ tupleFinset xs = B.dom := by
      simpa [DomTeam.extendRelTuple_dom] using Finset.union_sdiff_cancel_right hdisj
    refine DomTeam.ext (by rw [DomTeam.teamGQ_dom, hsd]) fun s ↦ ?_
    rw [DomTeam.mem_teamGQ_iff, hsd]
    refine ⟨fun ⟨hds, hQ⟩ ↦ by_contra fun hsB ↦
        hempty ((fiberTuple_extendRelTuple_eq hinj hdisj F hds).2 hsB ▸ hQ),
      fun hsB ↦ let hds := B.mem_dom s hsB
        ⟨hds, (fiberTuple_extendRelTuple_eq hinj hdisj F hds).1 hsB ▸ hFQ s hsB⟩⟩
  · rintro ⟨Y, hxsY, hYeq, hY⟩
    have hYsd : Y.dom \ tupleFinset xs = (X.teamExList (tupleList xs)).dom := by
      simpa [DomTeam.teamGQ_dom] using congrArg DomTeam.dom hYeq
    refine ⟨fun s ↦ Y.fiberTuple xs s,
      fun s hs ↦ by rw [← hYeq, DomTeam.mem_teamGQ_iff] at hs; exact hs.2, hY.anti ⟨?_, ?_⟩⟩
    · rw [DomTeam.extendRelTuple_dom, ← hYsd]
      exact Finset.sdiff_union_of_subset (tupleFinset_subset_of_forall hxsY)
    · rintro _ ⟨s, _, a, ha, rfl⟩
      exact (DomTeam.mem_fiberTuple_iff_of_inj hinj hxsY
        (hYsd ▸ (X.teamExList (tupleList xs)).mem_dom s ‹_›)).mp ha

/-- Arity signature extending `arity` with `Q₁`, `Q₂`, and `Q₁ · Q₂`. -/
@[expose] def iterSumArity (arity : ι → ℕ) : ι ⊕ Fin 3 → ℕ
  | .inl i => arity i | .inr 0 => 1 | .inr 1 => 1 | .inr 2 => 2

/-- Quantifier family interpreting `inr 0 ↦ Q₁`, `inr 1 ↦ Q₂`, and `inr 2 ↦ GQ.iter Q₁ Q₂`. -/
@[expose] def iterSumFamily (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) :
    ∀ i : ι ⊕ Fin 3, GeneralizedQuantifier.{v} (iterSumArity arity i)
  | .inl i => Q i | .inr 0 => Q₁ | .inr 1 => Q₂ | .inr 2 => GQ.iter Q₁ Q₂

/-- Repaired Theorem (`quantifiers_by_teams_arxiv.tex`, lines 958–966). -/
theorem mtQModels_iter_iff (Q : ∀ i : ι, GeneralizedQuantifier.{v} (arity i))
    (Q₁ Q₂ : GeneralizedQuantifier.{v} 1) {X : DomTeam V M} {x y : V}
    (hxy : x ≠ y) (hyX : y ∉ X.dom) (φ : MtQFormula L (iterSumArity arity) V) :
    MtQModels (iterSumFamily Q Q₁ Q₂) X (.gq (.inr 2) ![x, y] φ) ↔
      MtQModels (iterSumFamily Q Q₁ Q₂) X (.gq (.inr 0) ![x] (.gq (.inr 1) ![y] φ)) := by
  have hExXY : X.teamExList (tupleList ![x, y]) = X.teamEx x := by
    simp [tupleList_two, DomTeam.teamEx_of_notMem hyX]
  have hExX : X.teamExList (tupleList ![x]) = X.teamEx x := by simp [tupleList_one]
  simp only [MtQModels, iterSumFamily, iterSumArity]; constructor
  · rintro ⟨Y, hxyY, hYeq, hY⟩
    have hxY : x ∈ Y.dom := hxyY 0; have hyY : y ∈ Y.dom := hxyY 1
    let Z := Y.teamGQ Q₂ ![y]
    have hxZ : x ∈ Z.dom := by simp [Z, Finset.mem_sdiff, hxY, hxy]
    have hyZ : y ∉ Z.dom := by simp [Z]
    refine ⟨Z, fun j ↦ by rw [Fin.eq_zero j]; exact hxZ,
      by rw [hExX, ← hExXY, DomTeam.teamGQ_iter Q₁ Q₂ hxy hxY hyY, hYeq],
      ⟨Y, fun j ↦ by rw [Fin.eq_zero j]; exact hyY,
        by simp [tupleList_one, DomTeam.teamEx_of_notMem hyZ, Z], hY⟩⟩
  · rintro ⟨Z, hxZ, hZeq, Y, hyY, hYeq, hY⟩
    have hyZ : y ∉ Z.dom := by
      have hdom : Z.dom \ {x} = X.dom.erase x := by
        have h1 := congrArg DomTeam.dom hZeq
        rwa [hExX, DomTeam.teamGQ_dom, tupleFinset_one, DomTeam.teamEx_dom] at h1
      intro hm; have h1 : y ∈ Z.dom \ {x} := Finset.mem_sdiff.mpr ⟨hm, by simp [hxy.symm]⟩
      rw [hdom] at h1; exact hyX (Finset.mem_erase.mp h1).2
    have hYeqZ : Y.teamGQ Q₂ ![y] = Z := by
      simpa [tupleList_one, DomTeam.teamEx_of_notMem hyZ] using hYeq
    have hxY0 : x ∈ Y.dom :=
      (Finset.mem_sdiff.mp (hYeqZ.symm ▸ hxZ 0 : x ∈ (Y.teamGQ Q₂ ![y]).dom)).1
    refine ⟨Y, fun j ↦ ?_, ?_, hY⟩
    · cases j using Fin.cases with
      | zero => exact hxY0 | succ j' => rw [Fin.eq_zero j']; exact hyY 0
    · rw [hExXY, ← hExX, ← DomTeam.teamGQ_iter Q₁ Q₂ hxy hxY0 (hyY 0), hYeqZ, hZeq]

end CoreTheorems

end

end Papers.arxiv_2404_17295
