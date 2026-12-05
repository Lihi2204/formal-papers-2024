module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# Poly-Alphabetic Code Trellises, Rectangular Codes, and Twin Merging

Formalization of Section 2.2 (`def:trellis`, `Th2Ksch`, `min`) and Section 4.3 (`algMerge`) of
Stylianou, Sidorenko, Deppe, and Boche (`arXiv:2410.07897v1`).

## Formalization notes
- For `C = ∅` (`n ≥ 2`), `C` is vacuously rectangular while no simple trellis presenting `C` is
  reduced; nonemptiness (`C.Nonempty`) is assumed in `th2Ksch_equiv_and_unique`.
- Uniqueness of a minimal trellis does not imply rectangularity (see `C₃` and
  `th2Ksch_nonempty_counterexample` in `Counterexamples.lean`).
- Minimality of `|E| - |V|` holds over reduced trellises (`T'.IsReduced`).
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

universe u u' v w u₁ u₂

/-! ## 1. Layered Trellises, Paths, Properties, and Isomorphisms -/

/-- A layered finite edge-labeled directed trellis of depth `n`. -/
structure Trellis (n : ℕ) (A : Fin n → Type v) where
  /-- Vertex type at layer `t`. -/
  V : Fin (n + 1) → Type u
  /-- Each vertex set `V t` is finite. -/
  [fintypeV : ∀ t, Fintype (V t)]
  /-- Each vertex set `V t` has decidable equality. -/
  [decEqV : ∀ t, DecidableEq (V t)]
  /-- Labeled directed edges from layer `t` to `t + 1`. -/
  E : (t : Fin n) → Finset (V t.castSucc × V t.succ × A t)

instance {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A) (t : Fin (n + 1)) :
    Fintype (T.V t) := T.fintypeV t
instance {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A) (t : Fin (n + 1)) :
    DecidableEq (T.V t) := T.decEqV t

namespace Trellis

/-- A length-`n` path through `T` from depth `0` to depth `n`. -/
@[ext] structure Path {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A) where
  /-- Vertex visited at each layer `t`. -/
  verts : (t : Fin (n + 1)) → T.V t
  /-- Edge label word along the path. -/
  word : (t : Fin n) → A t
  edge_mem : ∀ t : Fin n, (verts t.castSucc, verts t.succ, word t) ∈ T.E t

section Basic
variable {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
/-- Set of words realized by paths in `T`. -/
def code : Set ((t : Fin n) → A t) := Set.range (Path.word (T := T))
/-- Total number of vertices across all layers of `T`. -/
def numVertices : ℕ := ∑ t : Fin (n + 1), Fintype.card (T.V t)
/-- Total number of edges across all sections of `T`. -/
def numEdges : ℕ := ∑ t : Fin n, (T.E t).card
/-- Euler / cyclic-rank difference `|E| - |V|` of `T`. -/
def edgeVertexDiff : ℤ := (T.numEdges : ℤ) - (T.numVertices : ℤ)
/-- A trellis is simple if its root and goal layers each have a single vertex. -/
def IsSimple : Prop := Fintype.card (T.V 0) = 1 ∧ Fintype.card (T.V (Fin.last n)) = 1
/-- A trellis is reduced if every vertex lies on some path. -/
def IsReduced : Prop := ∀ (t : Fin (n + 1)) (v : T.V t), ∃ p : T.Path, p.verts t = v
/-- A trellis is one-to-one if distinct paths carry distinct words. -/
def IsOneToOne : Prop := Function.Injective (Path.word (T := T))
/-- `T` presents `C` if `T` is simple and its path code equals `C`. -/
def PresentsCode (C : Set ((t : Fin n) → A t)) : Prop := T.IsSimple ∧ T.code = C
/-- `T` is right-proper if outgoing edges from a vertex have distinct labels. -/
def IsRightProper : Prop := ∀ (t : Fin n) (v : T.V t.castSucc) (w₁ w₂ : T.V t.succ) (a : A t),
  (v, w₁, a) ∈ T.E t → (v, w₂, a) ∈ T.E t → w₁ = w₂
/-- `T` is left-proper if incoming edges to a vertex have distinct labels. -/
def IsLeftProper : Prop := ∀ (t : Fin n) (u₁ u₂ : T.V t.castSucc) (v : T.V t.succ) (a : A t),
  (u₁, v, a) ∈ T.E t → (u₂, v, a) ∈ T.E t → u₁ = u₂
/-- `T` is biproper if it is both right-proper and left-proper. -/
def IsBiproper : Prop := T.IsRightProper ∧ T.IsLeftProper
/-- `T` has right twins if two distinct vertices share an incoming vertex and label. -/
def HasRightTwins : Prop := ∃ (t : Fin n) (v : T.V t.castSucc) (w₁ w₂ : T.V t.succ) (a : A t),
  w₁ ≠ w₂ ∧ (v, w₁, a) ∈ T.E t ∧ (v, w₂, a) ∈ T.E t
/-- `T` has left twins if two distinct vertices share an outgoing vertex and label. -/
def HasLeftTwins : Prop := ∃ (t : Fin n) (u₁ u₂ : T.V t.castSucc) (v : T.V t.succ) (a : A t),
  u₁ ≠ u₂ ∧ (u₁, v, a) ∈ T.E t ∧ (u₂, v, a) ∈ T.E t
/-- `T` is minimal for `C` (within vertex universe `u`) if it minimizes `numVertices`. -/
def IsMinimal (C : Set ((t : Fin n) → A t)) : Prop :=
  T.PresentsCode C ∧ ∀ (T' : Trellis.{u, v} n A), T'.PresentsCode C → T.numVertices ≤ T'.numVertices
@[simp] lemma mem_code_iff {c : (t : Fin n) → A t} : c ∈ T.code ↔ ∃ p : T.Path, p.word = c :=
  Iff.rfl
theorem isRightProper_iff_no_rightTwins : T.IsRightProper ↔ ¬ T.HasRightTwins :=
  ⟨fun hr ⟨t, v, w₁, w₂, a, hne, h1, h2⟩ ↦ hne (hr t v w₁ w₂ a h1 h2),
   fun h t v w₁ w₂ a h1 h2 ↦ by_contra fun hne ↦ h ⟨t, v, w₁, w₂, a, hne, h1, h2⟩⟩
theorem isLeftProper_iff_no_leftTwins : T.IsLeftProper ↔ ¬ T.HasLeftTwins :=
  ⟨fun hl ⟨t, u₁, u₂, v, a, hne, h1, h2⟩ ↦ hne (hl t u₁ u₂ v a h1 h2),
   fun h t u₁ u₂ v a h1 h2 ↦ by_contra fun hne ↦ h ⟨t, u₁, u₂, v, a, hne, h1, h2⟩⟩
theorem isBiproper_iff_no_twins : T.IsBiproper ↔ ¬ T.HasRightTwins ∧ ¬ T.HasLeftTwins := by
  rw [IsBiproper, isRightProper_iff_no_rightTwins, isLeftProper_iff_no_leftTwins]
lemma subsingleton_V_zero {T : Trellis.{u, v} n A} (hS : T.IsSimple) : Subsingleton (T.V 0) :=
  Fintype.card_le_one_iff_subsingleton.mp hS.1.le
lemma subsingleton_V_last {T : Trellis.{u, v} n A} (hS : T.IsSimple) :
    Subsingleton (T.V (Fin.last n)) := Fintype.card_le_one_iff_subsingleton.mp hS.2.le
lemma nonempty_V_zero {T : Trellis.{u, v} n A} (hS : T.IsSimple) : Nonempty (T.V 0) :=
  Fintype.card_pos_iff.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hS.1.symm.le)
end Basic
end Trellis

/-- Isomorphism of trellises across vertex universes. -/
@[ext] structure TrellisIso {n : ℕ} {A : Fin n → Type v}
    (T₁ : Trellis.{u₁, v} n A) (T₂ : Trellis.{u₂, v} n A) where
  /-- Layerwise bijection on vertex sets. -/
  vertEquiv : ∀ t : Fin (n + 1), T₁.V t ≃ T₂.V t
  edge_iff : ∀ (t : Fin n) (u : T₁.V t.castSucc) (w : T₁.V t.succ) (a : A t),
    (u, w, a) ∈ T₁.E t ↔ (vertEquiv t.castSucc u, vertEquiv t.succ w, a) ∈ T₂.E t

namespace TrellisIso
variable {n : ℕ} {A : Fin n → Type v} {T₁ : Trellis.{u₁, v} n A} {T₂ : Trellis.{u₂, v} n A}
/-- Identity trellis isomorphism. -/
def refl (T : Trellis.{u, v} n A) : TrellisIso T T := ⟨fun _ ↦ Equiv.refl _, fun _ _ _ _ ↦ Iff.rfl⟩
/-- Inverse trellis isomorphism. -/
def symm (e : TrellisIso T₁ T₂) : TrellisIso T₂ T₁ :=
  ⟨fun t ↦ (e.vertEquiv t).symm, fun t u w a ↦ by simpa using
    (e.edge_iff t ((e.vertEquiv t.castSucc).symm u) ((e.vertEquiv t.succ).symm w) a).symm⟩
/-- Composition of trellis isomorphisms. -/
def trans {T₃ : Trellis.{w, v} n A} (e₁ : TrellisIso T₁ T₂) (e₂ : TrellisIso T₂ T₃) :
    TrellisIso T₁ T₃ :=
  ⟨fun t ↦ (e₁.vertEquiv t).trans (e₂.vertEquiv t),
   fun t u w a ↦ (e₁.edge_iff t u w a).trans (e₂.edge_iff t _ _ a)⟩
/-- Induced bijection on paths preserving edge labels. -/
def mapPath (e : TrellisIso T₁ T₂) : T₁.Path ≃ T₂.Path where
  toFun p := ⟨fun t ↦ e.vertEquiv t (p.verts t), p.word,
    fun t ↦ (e.edge_iff t _ _ _).mp (p.edge_mem t)⟩
  invFun q := ⟨fun t ↦ (e.vertEquiv t).symm (q.verts t), q.word,
    fun t ↦ by rw [e.edge_iff]; simpa using q.edge_mem t⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
@[simp] lemma mapPath_verts (e : TrellisIso T₁ T₂) (p : T₁.Path) (t : Fin (n + 1)) :
    (e.mapPath p).verts t = e.vertEquiv t (p.verts t) := rfl
@[simp] lemma mapPath_word (e : TrellisIso T₁ T₂) (p : T₁.Path) : (e.mapPath p).word = p.word := rfl
lemma numVertices_eq (e : TrellisIso T₁ T₂) : T₁.numVertices = T₂.numVertices :=
  Finset.sum_congr rfl fun t _ ↦ Fintype.card_congr (e.vertEquiv t)
lemma numEdges_eq (e : TrellisIso T₁ T₂) : T₁.numEdges = T₂.numEdges :=
  Finset.sum_congr rfl fun t _ ↦ Finset.card_bij'
    (fun x _ ↦ (e.vertEquiv t.castSucc x.1, e.vertEquiv t.succ x.2.1, x.2.2))
    (fun y _ ↦ ((e.vertEquiv t.castSucc).symm y.1, (e.vertEquiv t.succ).symm y.2.1, y.2.2))
    (fun _ hx ↦ (e.edge_iff t _ _ _).mp hx)
    (fun _ hy ↦ (e.edge_iff t _ _ _).mpr (by simpa using hy))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
lemma code_eq (e : TrellisIso T₁ T₂) : T₁.code = T₂.code := by
  ext c; exact ⟨fun ⟨p, hp⟩ ↦ ⟨e.mapPath p, hp⟩, fun ⟨q, hq⟩ ↦ ⟨e.mapPath.symm q, hq⟩⟩
lemma isSimple_iff (e : TrellisIso T₁ T₂) : T₁.IsSimple ↔ T₂.IsSimple := by
  simp only [Trellis.IsSimple, Fintype.card_congr (e.vertEquiv 0),
    Fintype.card_congr (e.vertEquiv (Fin.last n))]
lemma presentsCode_iff (e : TrellisIso T₁ T₂) {C : Set ((t : Fin n) → A t)} :
    T₁.PresentsCode C ↔ T₂.PresentsCode C := by
  simp only [Trellis.PresentsCode, e.isSimple_iff, e.code_eq]
lemma isReduced_iff (e : TrellisIso T₁ T₂) : T₁.IsReduced ↔ T₂.IsReduced :=
  ⟨fun h t v₂ ↦ let ⟨p, hp⟩ := h t ((e.vertEquiv t).symm v₂); ⟨e.mapPath p, by simp [hp]⟩,
   fun h t v₁ ↦ let ⟨q, hq⟩ := h t (e.vertEquiv t v₁); ⟨e.mapPath.symm q, by simp [mapPath, hq]⟩⟩
private lemma isBiproper_mp {U₁ : Trellis.{u₁, v} n A} {U₂ : Trellis.{u₂, v} n A}
    (e : TrellisIso U₁ U₂) (h : U₁.IsBiproper) : U₂.IsBiproper :=
  ⟨fun t _ _ _ a ha hb ↦ (e.vertEquiv _).symm.injective
      (h.1 t _ _ _ a ((e.symm.edge_iff t _ _ a).mp ha) ((e.symm.edge_iff t _ _ a).mp hb)),
   fun t _ _ _ a ha hb ↦ (e.vertEquiv _).symm.injective
      (h.2 t _ _ _ a ((e.symm.edge_iff t _ _ a).mp ha) ((e.symm.edge_iff t _ _ a).mp hb))⟩
lemma isBiproper_iff (e : TrellisIso T₁ T₂) : T₁.IsBiproper ↔ T₂.IsBiproper :=
  ⟨isBiproper_mp e, isBiproper_mp e.symm⟩
end TrellisIso

/-- Copy of `T` whose vertex layers live in universe `w`. -/
noncomputable def Trellis.liftFin {n : ℕ} {A : Fin n → Type v}
    (T : Trellis.{u, v} n A) : Trellis.{w, v} n A where
  V t := ULift.{w} (Fin (Fintype.card (T.V t)))
  fintypeV _ := inferInstance; decEqV _ := inferInstance
  E t :=
    let eqv s := (Fintype.equivFin (T.V s)).trans Equiv.ulift.{w}.symm
    (T.E t).map ((eqv t.castSucc).prodCongr ((eqv t.succ).prodCongr (Equiv.refl _))).toEmbedding

/-- Isomorphism between `T` and `T.liftFin`. -/
noncomputable def Trellis.liftFinIso {n : ℕ} {A : Fin n → Type v}
    (T : Trellis.{u, v} n A) : TrellisIso T (T.liftFin : Trellis.{w, v} n A) where
  vertEquiv t := (Fintype.equivFin (T.V t)).trans Equiv.ulift.{w}.symm
  edge_iff t u w a := by
    let eqv s := (Fintype.equivFin (T.V s)).trans Equiv.ulift.{w}.symm
    change _ ↔ ((eqv t.castSucc).prodCongr ((eqv t.succ).prodCongr (Equiv.refl _)))
      (u, w, a) ∈ (T.E t).map _
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]

/-! ## 2. Prefix/Suffix Splits, Path Splicing, and Rectangular Codes -/

section Words
variable {n : ℕ} {A : Fin n → Type v}
/-- Prefix of a word up to cut `t`. -/
abbrev PrefixWord (A : Fin n → Type v) (t : Fin (n + 1)) : Type v :=
  (i : { i : Fin n // i.1 < t.1 }) → A i.1
/-- Suffix of a word starting at cut `t`. -/
abbrev SuffixWord (A : Fin n → Type v) (t : Fin (n + 1)) : Type v :=
  (i : { i : Fin n // t.1 ≤ i.1 }) → A i.1
/-- Prefix subword of `c` before cut `t`. -/
def prefixWord (t : Fin (n + 1)) (c : (i : Fin n) → A i) : PrefixWord A t := fun i ↦ c i.1
/-- Suffix subword of `c` from cut `t` onward. -/
def suffixWord (t : Fin (n + 1)) (c : (i : Fin n) → A i) : SuffixWord A t := fun i ↦ c i.1
/-- Concatenation of a prefix and suffix across cut `t`. -/
def joinWord (t : Fin (n + 1)) (p : PrefixWord A t) (f : SuffixWord A t) : (i : Fin n) → A i :=
  fun i ↦ if h : i.1 < t.1 then p ⟨i, h⟩ else f ⟨i, Nat.le_of_not_lt h⟩
@[simp] lemma prefix_join (t : Fin (n + 1)) (p : PrefixWord A t) (f : SuffixWord A t) :
    prefixWord t (joinWord t p f) = p := funext fun i ↦ by simp [prefixWord, joinWord, i.2]
@[simp] lemma suffix_join (t : Fin (n + 1)) (p : PrefixWord A t) (f : SuffixWord A t) :
    suffixWord t (joinWord t p f) = f :=
  funext fun i ↦ by simp [suffixWord, joinWord, Nat.not_lt_of_ge i.2]
@[simp] lemma join_prefix_suffix (t : Fin (n + 1)) (c : (i : Fin n) → A i) :
    joinWord t (prefixWord t c) (suffixWord t c) = c :=
  funext fun i ↦ by by_cases h : i.1 < t.1 <;> simp [joinWord, prefixWord, suffixWord, h]
/-- Append symbol `a : A t` to a prefix at cut `t.castSucc`. -/
def snocPrefix (t : Fin n) (p : PrefixWord A t.castSucc) (a : A t) : PrefixWord A t.succ :=
  fun i ↦ if h : i.1 = t then cast (congrArg A h.symm) a else
    p ⟨i.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) fun h' ↦ h (Fin.ext h')⟩
/-- Prepend symbol `a : A t` to a suffix at cut `t.succ`. -/
def consSuffix (t : Fin n) (a : A t) (f : SuffixWord A t.succ) : SuffixWord A t.castSucc :=
  fun i ↦ if h : i.1 = t then cast (congrArg A h.symm) a else
    f ⟨i.1, Nat.lt_of_le_of_ne i.2 fun h' ↦ h (Fin.ext h'.symm)⟩
lemma join_snoc_eq_join_cons (t : Fin n) (p : PrefixWord A t.castSucc) (a : A t)
    (f : SuffixWord A t.succ) :
    joinWord t.succ (snocPrefix t p a) f = joinWord t.castSucc p (consSuffix t a f) := by
  funext i; dsimp only [joinWord, snocPrefix, consSuffix]
  by_cases hit : i = t
  · subst hit; simp
  · by_cases hlt : i.1 < t.1 <;> simp only [Fin.val_succ, Fin.val_castSucc,
      show i.1 < t.1 + 1 ↔ i.1 < t.1 from by have := Fin.val_ne_of_ne hit; omega, hlt, hit,
      ↓reduceDIte]
lemma snocPrefix_prefixWord (t : Fin n) (c : (i : Fin n) → A i) :
    snocPrefix t (prefixWord t.castSucc c) (c t) = prefixWord t.succ c := by
  funext ⟨_, _⟩; dsimp [snocPrefix, prefixWord]; split_ifs with h <;> first | (subst h; rfl) | rfl
lemma consSuffix_suffixWord (t : Fin n) (c : (i : Fin n) → A i) :
    consSuffix t (c t) (suffixWord t.succ c) = suffixWord t.castSucc c := by
  funext ⟨_, _⟩; dsimp [consSuffix, suffixWord]; split_ifs with h <;> first | (subst h; rfl) | rfl
/-- A code `C` is rectangular if at every cut `t`, `{(a,c), (a,d), (b,c)} ⊆ C → (b,d) ∈ C`. -/
def IsRectangular (C : Set ((i : Fin n) → A i)) : Prop :=
  ∀ (t : Fin (n + 1)) (a b : PrefixWord A t) (c d : SuffixWord A t),
    joinWord t a c ∈ C → joinWord t a d ∈ C → joinWord t b c ∈ C → joinWord t b d ∈ C
theorem isRectangular_iff_interior {C : Set ((i : Fin n) → A i)} (hn : 1 < n) :
    IsRectangular C ↔ ∀ (t : Fin (n + 1)), 1 ≤ t.1 → t.1 ≤ n - 1 →
      ∀ (a b : PrefixWord A t) (c d : SuffixWord A t),
        joinWord t a c ∈ C → joinWord t a d ∈ C → joinWord t b c ∈ C → joinWord t b d ∈ C := by
  refine ⟨fun h t _ _ ↦ h t, fun h t a b c d hac had hbc ↦ ?_⟩
  by_cases ht0 : t.1 = 0
  · obtain rfl : a = b := funext fun i ↦ absurd i.2 (by omega); exact had
  · by_cases htn : t.1 = n
    · obtain rfl : c = d := funext fun i ↦ absurd i.2 (by have := i.1.2; omega); exact hbc
    · exact h t (by omega) (by omega) a b c d hac had hbc
end Words

section PathSplicing
variable {n : ℕ} {A : Fin n → Type v}
lemma Trellis.Path.verts_eq_of_isRightProper {T : Trellis.{u, v} n A} (hS : T.IsSimple)
    (hR : T.IsRightProper) {p₁ p₂ : T.Path} {t : Fin (n + 1)}
    (hw : prefixWord t p₁.word = prefixWord t p₂.word) : p₁.verts t = p₂.verts t := by
  suffices ∀ (k : ℕ) (hk : k ≤ t.1), p₁.verts ⟨k, by omega⟩ = p₂.verts ⟨k, by omega⟩ from
    this t.1 le_rfl
  intro k hk; induction k with
  | zero => exact @Subsingleton.elim _ (T.subsingleton_V_zero hS) _ _
  | succ k ih =>
    let s : Fin n := ⟨k, by omega⟩
    have hprev : p₁.verts s.castSucc = p₂.verts s.castSucc := ih (by omega)
    have hws : p₁.word s = p₂.word s := congr_fun hw ⟨s, by simp [s]; omega⟩
    have he := p₁.edge_mem s; rw [hprev, hws] at he; exact hR s _ _ _ _ he (p₂.edge_mem s)
lemma Trellis.Path.verts_eq_of_isLeftProper {T : Trellis.{u, v} n A} (hS : T.IsSimple)
    (hL : T.IsLeftProper) {p₁ p₂ : T.Path} {t : Fin (n + 1)}
    (hw : suffixWord t p₁.word = suffixWord t p₂.word) : p₁.verts t = p₂.verts t := by
  suffices ∀ d (t : Fin (n + 1)), n - t.1 = d →
      suffixWord t p₁.word = suffixWord t p₂.word → p₁.verts t = p₂.verts t from
    this (n - t.1) t rfl hw
  intro d; induction d with
  | zero =>
    intro t hd _; obtain rfl : t = Fin.last n := Fin.ext (by have := t.2; simp; omega)
    exact @Subsingleton.elim _ (T.subsingleton_V_last hS) _ _
  | succ d ih =>
    intro t hd hwt; let s : Fin n := ⟨t.1, by omega⟩
    have hws : p₁.word s = p₂.word s := congr_fun hwt ⟨s, by simp [s]⟩
    have he := p₁.edge_mem s
    rw [ih s.succ (by simp [s]; omega) (funext fun i ↦
      congr_fun hwt ⟨i.1, by have := i.2; simp only [s, Fin.val_succ] at this; omega⟩), hws] at he
    exact hL s _ _ _ _ he (p₂.edge_mem s)
/-- Splice path `p₁` before layer `t` with path `p₂` from layer `t` onward. -/
def Trellis.Path.splice {T : Trellis.{u, v} n A} (t : Fin (n + 1)) (p₁ p₂ : T.Path)
    (hv : p₁.verts t = p₂.verts t) : T.Path where
  verts i := if i.1 ≤ t.1 then p₁.verts i else p₂.verts i
  word := joinWord t (prefixWord t p₁.word) (suffixWord t p₂.word)
  edge_mem s := by
    dsimp only [joinWord, prefixWord, suffixWord]; simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs with h1 h2 h3
    all_goals first | exact p₁.edge_mem s | exact p₂.edge_mem s | omega |
      (rw [show p₁.verts s.castSucc = p₂.verts s.castSucc by
        rw [show s.castSucc = t from Fin.ext (by simp; omega), hv]]; exact p₂.edge_mem s)
@[simp] lemma Trellis.Path.splice_word {T : Trellis.{u, v} n A} (t : Fin (n + 1)) (p₁ p₂ : T.Path)
    (hv : p₁.verts t = p₂.verts t) : (Trellis.Path.splice t p₁ p₂ hv).word =
      joinWord t (prefixWord t p₁.word) (suffixWord t p₂.word) := rfl
/-- Splice `p₁` up to `t.castSucc`, edge label `a`, and `p₂` from `t.succ`. -/
def Trellis.Path.spliceEdge {T : Trellis.{u, v} n A} (t : Fin n) (p₁ p₂ : T.Path)
    (a : A t) (he : (p₁.verts t.castSucc, p₂.verts t.succ, a) ∈ T.E t) : T.Path where
  verts i := if i.1 ≤ t.1 then p₁.verts i else p₂.verts i
  word s :=
    if h : s = t then cast (congrArg A h.symm) a else if s.1 < t.1 then p₁.word s else p₂.word s
  edge_mem s := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    by_cases hs : s = t
    · subst hs; simp [he]
    · have := Fin.val_ne_of_ne hs
      by_cases hlt : s.1 < t.1 <;>
        simp [hs, hlt, show s.1 ≤ t.1 ↔ s.1 < t.1 from by omega,
          show s.1 + 1 ≤ t.1 ↔ s.1 < t.1 from by omega, p₁.edge_mem s, p₂.edge_mem s]
@[simp] lemma Trellis.Path.spliceEdge_word_eq {T : Trellis.{u, v} n A} (t : Fin n) (p₁ p₂ : T.Path)
    (a : A t) (he : (p₁.verts t.castSucc, p₂.verts t.succ, a) ∈ T.E t) :
    (Trellis.Path.spliceEdge t p₁ p₂ a he).word t = a := by simp [Trellis.Path.spliceEdge]
lemma Trellis.Path.throughEdge {T : Trellis.{u, v} n A} (hR : T.IsReduced) (t : Fin n)
    {u : T.V t.castSucc} {w : T.V t.succ} {a : A t} (he : (u, w, a) ∈ T.E t) :
    ∃ p : T.Path, p.verts t.castSucc = u ∧ p.verts t.succ = w ∧ p.word t = a := by
  obtain ⟨p₁, hp₁⟩ := hR t.castSucc u; obtain ⟨p₂, hp₂⟩ := hR t.succ w
  exact ⟨Trellis.Path.spliceEdge t p₁ p₂ a (by simpa [hp₁, hp₂] using he),
    by simp [Trellis.Path.spliceEdge, hp₁], by simp [Trellis.Path.spliceEdge, hp₂], by simp⟩
end PathSplicing

/-! ## 3. Canonical Future-Set Trellis -/

section Canonical
variable {n : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
/-- Future suffix set of a prefix `p` in code `C` at cut `t`. -/
noncomputable def futureSet (C : Set ((i : Fin n) → A i)) (t : Fin (n + 1))
    (p : PrefixWord A t) : Finset (SuffixWord A t) := by
  classical
  have : Fintype (SuffixWord A t) := Fintype.ofFinite _
  exact Finset.univ.filter (fun f ↦ joinWord t p f ∈ C)
@[simp] lemma mem_futureSet_iff {C : Set ((i : Fin n) → A i)} {t : Fin (n + 1)}
    {p : PrefixWord A t} {f : SuffixWord A t} : f ∈ futureSet C t p ↔ joinWord t p f ∈ C := by
  classical
  simp [futureSet]
private lemma futureSet_nonempty_of_mem {C : Set ((i : Fin n) → A i)} (t : Fin (n + 1))
    {c : (i : Fin n) → A i} (hc : c ∈ C) : (futureSet C t (prefixWord t c)).Nonempty :=
  ⟨suffixWord t c, by simpa using hc⟩
/-- Vertex type of the canonical trellis of `C` at layer `t`. -/
def CanonicalVertex (C : Set ((i : Fin n) → A i)) (t : Fin (n + 1)) : Type v :=
  { S : Finset (SuffixWord A t) // S.Nonempty ∧ ∃ p : PrefixWord A t, S = futureSet C t p }
/-- Canonical future-set trellis associated to a code `C`. -/
noncomputable def canonicalTrellis (C : Set ((i : Fin n) → A i)) : Trellis.{v, v} n A where
  V := CanonicalVertex C
  fintypeV t := by
    classical
    have : Fintype (SuffixWord A t) := Fintype.ofFinite _; exact Subtype.fintype _
  decEqV _ := Classical.decEq _
  E t := by
    classical
    have : Fintype (A t) := Fintype.ofFinite _
    have : ∀ s, Fintype (SuffixWord A s) := fun _ ↦ Fintype.ofFinite _
    have : ∀ s, Fintype (CanonicalVertex C s) := fun _ ↦ Subtype.fintype _
    exact Finset.univ.filter fun e ↦ ∃ p : PrefixWord A t.castSucc,
      e.1.1 = futureSet C t.castSucc p ∧ e.2.1.1 = futureSet C t.succ (snocPrefix t p e.2.2)
@[simp] lemma mem_canonicalTrellis_E {C : Set ((i : Fin n) → A i)} {t : Fin n}
    {u : CanonicalVertex C t.castSucc} {w : CanonicalVertex C t.succ} {a : A t} :
    (u, w, a) ∈ (canonicalTrellis C).E t ↔ ∃ p : PrefixWord A t.castSucc,
      u.1 = futureSet C t.castSucc p ∧ w.1 = futureSet C t.succ (snocPrefix t p a) := by
  classical
  dsimp only [canonicalTrellis]; erw [Finset.mem_filter]; simp
private lemma futureSet_snoc_eq_iff {C : Set ((i : Fin n) → A i)} {t : Fin n}
    {p₁ p₂ : PrefixWord A t.castSucc} (a : A t)
    (h : futureSet C t.castSucc p₁ = futureSet C t.castSucc p₂) :
    futureSet C t.succ (snocPrefix t p₁ a) = futureSet C t.succ (snocPrefix t p₂ a) := by
  ext f; simp only [mem_futureSet_iff, join_snoc_eq_join_cons]
  simpa only [mem_futureSet_iff] using Finset.ext_iff.mp h (consSuffix t a f)
omit [∀ t, Finite (A t)] in
private lemma prefixWord_zero_eq (p q : PrefixWord A 0) : p = q :=
  funext fun i ↦ absurd i.2 (by simp)
omit [∀ t, Finite (A t)] in
private lemma suffixWord_last_eq (f g : SuffixWord A (Fin.last n)) : f = g :=
  funext fun i ↦ absurd i.2 (by simp)
theorem canonicalTrellis_isSimple {C : Set ((i : Fin n) → A i)} (hC : C.Nonempty) :
    (canonicalTrellis C).IsSimple := by
  obtain ⟨c₀, hc₀⟩ := hC
  refine ⟨Fintype.card_eq_one_iff.mpr ⟨⟨futureSet C 0 (prefixWord 0 c₀),
      futureSet_nonempty_of_mem 0 hc₀, _, rfl⟩, fun ⟨_, _, p, hp⟩ ↦ Subtype.ext (hp ▸
      congrArg (futureSet C 0) (prefixWord_zero_eq p _))⟩,
    Fintype.card_eq_one_iff.mpr ⟨⟨futureSet C (Fin.last n) (prefixWord (Fin.last n) c₀),
      futureSet_nonempty_of_mem (Fin.last n) hc₀, _, rfl⟩, fun ⟨_, ⟨f₀, hf₀⟩, _, rfl⟩ ↦
      Subtype.ext (Finset.ext fun f ↦ by
        simp only [mem_futureSet_iff]; refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
        · rw [suffixWord_last_eq f (suffixWord (Fin.last n) c₀), join_prefix_suffix]; exact hc₀
        · rw [suffixWord_last_eq f f₀]; simpa [mem_futureSet_iff] using hf₀)⟩⟩
theorem canonicalTrellis_isRightProper (C : Set ((i : Fin n) → A i)) :
    (canonicalTrellis C).IsRightProper := by
  intro t v w₁ w₂ a h1 h2; erw [mem_canonicalTrellis_E] at h1 h2
  obtain ⟨_, hv₁, hw₁⟩ := h1; obtain ⟨_, hv₂, hw₂⟩ := h2
  exact Subtype.ext (hw₁.trans ((futureSet_snoc_eq_iff a (hv₁.symm.trans hv₂)).trans hw₂.symm))
theorem canonicalTrellis_isLeftProper {C : Set ((i : Fin n) → A i)} (hRect : IsRectangular C) :
    (canonicalTrellis C).IsLeftProper := by
  intro t u₁ u₂ v a h1 h2; erw [mem_canonicalTrellis_E] at h1 h2
  obtain ⟨p₁, hu₁, hv₁⟩ := h1; obtain ⟨p₂, hu₂, hv₂⟩ := h2
  obtain ⟨f₀, hf₀⟩ := (v : CanonicalVertex C t.succ).2.1
  have hf (p) (hv : v.1 = futureSet C t.succ (snocPrefix t p a)) :
      joinWord t.castSucc p (consSuffix t a f₀) ∈ C := by
    rw [← join_snoc_eq_join_cons, ← mem_futureSet_iff, ← hv]; exact hf₀
  apply Subtype.ext; rw [hu₁, hu₂]; ext g; simp only [mem_futureSet_iff]
  exact ⟨fun h ↦ hRect t.castSucc p₁ p₂ _ g (hf p₁ hv₁) h (hf p₂ hv₂),
    fun h ↦ hRect t.castSucc p₂ p₁ _ g (hf p₂ hv₂) h (hf p₁ hv₁)⟩
theorem canonicalTrellis_isBiproper {C : Set ((i : Fin n) → A i)} (hRect : IsRectangular C) :
    (canonicalTrellis C).IsBiproper :=
  ⟨canonicalTrellis_isRightProper C, canonicalTrellis_isLeftProper hRect⟩
private noncomputable def canonicalPathOfWord (C : Set ((i : Fin n) → A i))
    (c : (i : Fin n) → A i) (hc : c ∈ C) : (canonicalTrellis C).Path where
  verts t := ⟨futureSet C t (prefixWord t c), futureSet_nonempty_of_mem t hc, ⟨prefixWord t c, rfl⟩⟩
  word := c
  edge_mem t := by
    erw [mem_canonicalTrellis_E]
    exact ⟨prefixWord t.castSucc c, rfl, by simp [snocPrefix_prefixWord]⟩
theorem canonicalTrellis_isReduced (C : Set ((i : Fin n) → A i)) :
    (canonicalTrellis C).IsReduced := fun t S ↦ by
  obtain ⟨⟨f, hf⟩, p, hp⟩ := (S : CanonicalVertex C t).2
  exact ⟨canonicalPathOfWord C (joinWord t p f) (by rw [← mem_futureSet_iff, ← hp]; exact hf),
    Subtype.ext (by simp [canonicalPathOfWord, hp])⟩
theorem canonicalTrellis_code (C : Set ((i : Fin n) → A i)) : (canonicalTrellis C).code = C := by
  ext c; refine ⟨?_, fun hc ↦ ⟨canonicalPathOfWord C c hc, rfl⟩⟩; rintro ⟨path, rfl⟩
  have hverts : ∀ t : Fin (n + 1), (path.verts t).1 = futureSet C t (prefixWord t path.word) :=
    Fin.induction (by
        obtain ⟨_, p₀, hp₀⟩ := (path.verts 0 : CanonicalVertex C 0).2
        simpa [hp₀] using congrArg (futureSet C 0) (prefixWord_zero_eq p₀ _))
      (fun s ih ↦ by
        have he := path.edge_mem s; erw [mem_canonicalTrellis_E] at he; obtain ⟨q, hq1, hq2⟩ := he
        have hs := futureSet_snoc_eq_iff (path.word s) (hq1.symm.trans ih)
        rw [snocPrefix_prefixWord] at hs; exact hq2.trans hs)
  obtain ⟨f₀, hf₀⟩ := (path.verts (Fin.last n) : CanonicalVertex C (Fin.last n)).2.1
  rw [hverts (Fin.last n), suffixWord_last_eq f₀ (suffixWord (Fin.last n) path.word),
    mem_futureSet_iff, join_prefix_suffix] at hf₀
  exact hf₀
theorem canonicalTrellis_presentsCode {C : Set ((i : Fin n) → A i)} (hC : C.Nonempty) :
    (canonicalTrellis C).PresentsCode C := ⟨canonicalTrellis_isSimple hC, canonicalTrellis_code C⟩
end Canonical

/-! ## 4. Repaired Minimality Theorem (`min_of_isReduced_isBiproper`) -/

section Minimality
variable {n : ℕ} {A : Fin n → Type v}
lemma isOneToOne_of_isSimple_isRightProper {T : Trellis.{u, v} n A}
    (hS : T.IsSimple) (hR : T.IsRightProper) : T.IsOneToOne := fun _ _ hw ↦ by
  ext t; · exact Trellis.Path.verts_eq_of_isRightProper hS hR (congrArg (prefixWord t) hw)
  · exact congr_fun hw t
private lemma path_of_word {T₁ : Trellis.{u₁, v} n A} {T₂ : Trellis.{u₂, v} n A}
    (h : T₁.code = T₂.code) (p₁ : T₁.Path) : ∃ p₂ : T₂.Path, p₂.word = p₁.word := by
  rw [← Trellis.mem_code_iff, ← h]; exact ⟨p₁, rfl⟩
private abbrev ActiveVert (T' : Trellis.{u', v} n A) (t : Fin (n + 1)) : Type u' :=
  { v' : T'.V t // ∃ p' : T'.Path, p'.verts t = v' }
private lemma active_unique {C : Set ((i : Fin n) → A i)} {T : Trellis.{u, v} n A}
    {T' : Trellis.{u', v} n A} (hP : T.PresentsCode C) (hB : T.IsBiproper) (hC' : T'.code = C)
    {t : Fin (n + 1)} {p'₁ p'₂ : T'.Path} (hv : p'₁.verts t = p'₂.verts t)
    {p₁ p₂ : T.Path} (hw₁ : p₁.word = p'₁.word) (hw₂ : p₂.word = p'₂.word) :
    p₁.verts t = p₂.verts t := by
  obtain ⟨q, hq⟩ := path_of_word (hC'.trans hP.2.symm) (Trellis.Path.splice t p'₁ p'₂ hv)
  exact (Trellis.Path.verts_eq_of_isRightProper hP.1 hB.1 (p₁ := p₁) (p₂ := q)
    (by rw [hw₁, hq, Trellis.Path.splice_word, prefix_join])).trans
    (Trellis.Path.verts_eq_of_isLeftProper hP.1 hB.2 (p₁ := q) (p₂ := p₂)
    (by rw [hq, hw₂, Trellis.Path.splice_word, suffix_join]))
private noncomputable def projActiveVert {C : Set ((i : Fin n) → A i)}
    {T : Trellis.{u, v} n A} {T' : Trellis.{u', v} n A} (hP : T.PresentsCode C)
    (hC' : T'.code = C) (t : Fin (n + 1)) (v' : ActiveVert T' t) : T.V t :=
  (Classical.choose (path_of_word (hC'.trans hP.2.symm) (Classical.choose v'.2))).verts t
private lemma projActiveVert_eq {C : Set ((i : Fin n) → A i)} {T : Trellis.{u, v} n A}
    {T' : Trellis.{u', v} n A} (hP : T.PresentsCode C) (hB : T.IsBiproper) (hC' : T'.code = C)
    {t : Fin (n + 1)} {v' : ActiveVert T' t} {p' : T'.Path} (hv' : p'.verts t = v'.1)
    {p : T.Path} (hw : p.word = p'.word) : projActiveVert hP hC' t v' = p.verts t :=
  active_unique hP hB hC' ((Classical.choose_spec v'.2).trans hv'.symm)
    (Classical.choose_spec (path_of_word (hC'.trans hP.2.symm) (Classical.choose v'.2))) hw
private lemma projActiveVert_surjective {C : Set ((i : Fin n) → A i)} {T : Trellis.{u, v} n A}
    {T' : Trellis.{u', v} n A} (hP : T.PresentsCode C) (hR : T.IsReduced) (hB : T.IsBiproper)
    (hC' : T'.code = C) (t : Fin (n + 1)) :
    Function.Surjective (projActiveVert hP hC' t : ActiveVert T' t → T.V t) := fun v ↦ by
  obtain ⟨p, rfl⟩ := hR t v; obtain ⟨p', hp'w⟩ := path_of_word (hP.2.trans hC'.symm) p
  exact ⟨⟨p'.verts t, ⟨p', rfl⟩⟩, projActiveVert_eq hP hB hC' rfl hp'w.symm⟩
lemma card_vert_le_of_isReduced_isBiproper {C : Set ((i : Fin n) → A i)}
    {T : Trellis.{u, v} n A} {T' : Trellis.{u', v} n A} (hP : T.PresentsCode C)
    (hR : T.IsReduced) (hB : T.IsBiproper) (hC' : T'.code = C) (t : Fin (n + 1)) :
    Fintype.card (T.V t) ≤ Fintype.card (T'.V t) := by
  classical
  exact (Fintype.card_le_of_surjective _
    (projActiveVert_surjective hP hR hB hC' t)).trans (Fintype.card_subtype_le _)
lemma card_edge_le_of_isReduced_isBiproper {C : Set ((i : Fin n) → A i)}
    {T : Trellis.{u, v} n A} {T' : Trellis.{u', v} n A} (hP : T.PresentsCode C)
    (hR : T.IsReduced) (hB : T.IsBiproper) (hC' : T'.code = C) (t : Fin n) :
    (T.E t).card ≤ (T'.E t).card := by
  classical
  let AE := { e' : T'.E t // ∃ q' : T'.Path,
    q'.verts t.castSucc = e'.1.1 ∧ q'.verts t.succ = e'.1.2.1 ∧ q'.word t = e'.1.2.2 }
  let g : AE → T.E t := fun e' ↦
    let p := Classical.choose (path_of_word (hC'.trans hP.2.symm) (Classical.choose e'.2))
    ⟨(p.verts t.castSucc, p.verts t.succ, p.word t), p.edge_mem t⟩
  have hsurj : Function.Surjective g := fun ⟨⟨u, w, a⟩, he⟩ ↦ by
    obtain ⟨p, hpu, hpw, hpa⟩ := Trellis.Path.throughEdge hR t he
    obtain ⟨p', hp'w⟩ := path_of_word (hP.2.trans hC'.symm) p
    let hex' : ∃ q' : T'.Path, q'.verts t.castSucc = p'.verts t.castSucc ∧
        q'.verts t.succ = p'.verts t.succ ∧ q'.word t = p'.word t := ⟨p', rfl, rfl, rfl⟩
    refine ⟨⟨⟨_, p'.edge_mem t⟩, hex'⟩, Subtype.ext ?_⟩
    have hq' := Classical.choose_spec hex'
    have hqw := Classical.choose_spec (path_of_word (hC'.trans hP.2.symm) (Classical.choose hex'))
    exact Prod.ext (hpu ▸ active_unique hP hB hC' hq'.1 hqw hp'w.symm)
      (Prod.ext (hpw ▸ active_unique hP hB hC' hq'.2.1 hqw hp'w.symm)
        (by dsimp [g]; rw [hqw, hq'.2.2, ← hpa]; exact congr_fun hp'w t))
  simpa only [Fintype.card_coe] using
    (Fintype.card_le_of_surjective g hsurj).trans (Fintype.card_subtype_le _)

section CyclicRank
private abbrev VertIdx (T : Trellis.{u, v} n A) : Type u := Σ t : Fin (n + 1), T.V t
private abbrev EdgeIdx (T : Trellis.{u, v} n A) : Type (max u v) := Σ t : Fin n, T.E t
private def edgeSrc (T : Trellis.{u, v} n A) (e : EdgeIdx T) : VertIdx T := ⟨e.1.castSucc, e.2.1.1⟩
private def edgeTgt (T : Trellis.{u, v} n A) (e : EdgeIdx T) : VertIdx T := ⟨e.1.succ, e.2.1.2.1⟩
private def pushMap {α β : Type*} [Fintype α] [DecidableEq β] (φ : α → β) :
    (α → ℚ) →ₗ[ℚ] (β → ℚ) where
  toFun f := ∑ a : α, (f a) • Pi.single (φ a) 1
  map_add' _ _ := by simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
private lemma pushMap_single {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (φ : α → β) (a : α) : pushMap φ (Pi.single a 1) = Pi.single (φ a) 1 := by
  simp [pushMap, Pi.single_apply]
private lemma pushMap_comp {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [DecidableEq γ] (ψ : β → γ) (φ : α → β) (g : α → ℚ) :
    pushMap ψ (pushMap φ g) = pushMap (ψ ∘ φ) g := by
  classical
  simp [pushMap, map_sum, map_smul]
private def boundaryMap (T : Trellis.{u, v} n A) : (EdgeIdx T → ℚ) →ₗ[ℚ] (VertIdx T → ℚ) :=
  pushMap (edgeTgt T) - pushMap (edgeSrc T)
private def sumMap (T : Trellis.{u, v} n A) : (VertIdx T → ℚ) →ₗ[ℚ] ℚ where
  toFun y := ∑ v : VertIdx T, y v
  map_add' _ _ := Finset.sum_add_distrib; map_smul' _ _ := by simp [Finset.mul_sum]
private lemma sum_pushMap_smul {α β M : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [AddCommGroup M] [Module ℚ M] (φ : α → β) (z : α → ℚ) (F : β → M) :
    ∑ b : β, (pushMap φ z b) • F b = ∑ a : α, (z a) • F (φ a) := by
  classical
  simp only [pushMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply, Finset.sum_smul]
  rw [Finset.sum_comm]; simp
private lemma sumMap_boundaryMap (T : Trellis.{u, v} n A) (f : EdgeIdx T → ℚ) :
    sumMap T (boundaryMap T f) = 0 := by
  have h (φ : EdgeIdx T → VertIdx T) : ∑ v, pushMap φ f v = ∑ e, f e := by
    simpa using sum_pushMap_smul φ f (fun _ ↦ (1 : ℚ))
  simp [sumMap, boundaryMap, Finset.sum_sub_distrib, h]
private lemma boundaryMap_single (T : Trellis.{u, v} n A) [DecidableEq (EdgeIdx T)]
    (e : EdgeIdx T) :
    boundaryMap T (Pi.single e 1) = Pi.single (edgeTgt T e) 1 - Pi.single (edgeSrc T e) 1 := by
  rw [boundaryMap, LinearMap.sub_apply, pushMap_single, pushMap_single]
private def pathEdge {T : Trellis.{u, v} n A} (p : T.Path) (s : Fin n) : EdgeIdx T :=
  ⟨s, ⟨(p.verts s.castSucc, p.verts s.succ, p.word s), p.edge_mem s⟩⟩
private def prefixChain (T : Trellis.{u, v} n A) [DecidableEq (EdgeIdx T)]
    (p : T.Path) (k : Fin (n + 1)) : EdgeIdx T → ℚ :=
  ∑ s : Fin n, if s.1 < k.1 then Pi.single (pathEdge p s) 1 else 0
private def pathChain (T : Trellis.{u, v} n A) [DecidableEq (EdgeIdx T)]
    (p : T.Path) : EdgeIdx T → ℚ := ∑ s : Fin n, Pi.single (pathEdge p s) 1
private lemma boundaryMap_prefixChain (T : Trellis.{u, v} n A) [DecidableEq (EdgeIdx T)]
    (p : T.Path) (k : Fin (n + 1)) : boundaryMap T (prefixChain T p k) =
      Pi.single (⟨k, p.verts k⟩ : VertIdx T) 1 - Pi.single (⟨0, p.verts 0⟩ : VertIdx T) 1 := by
  refine Fin.induction (by simp [prefixChain]) (fun t ih ↦ ?_) k
  have hpre : prefixChain T p t.succ =
      prefixChain T p t.castSucc + Pi.single (pathEdge p t) (1 : ℚ) := by
    simp only [prefixChain, show (Pi.single (pathEdge p t) (1 : ℚ) : EdgeIdx T → ℚ) =
        ∑ s : Fin n, if s = t then Pi.single (pathEdge p s) 1 else 0 from by simp,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases lt_trichotomy s t with h | rfl | h
    · simp [show s.1 < t.1 + 1 from by omega, show s.1 < t.1 from h, h.ne]
    · simp
    · simp [show ¬ s.1 < t.1 + 1 from by omega, show ¬ s.1 < t.1 from by omega, h.ne']
  rw [hpre, map_add, ih, boundaryMap_single]; dsimp only [edgeTgt, edgeSrc, pathEdge]; abel
private lemma boundaryMap_pathChain (T : Trellis.{u, v} n A) [DecidableEq (EdgeIdx T)]
    (p : T.Path) : boundaryMap T (pathChain T p) =
      Pi.single (⟨Fin.last n, p.verts (Fin.last n)⟩ : VertIdx T) 1 -
        Pi.single (⟨0, p.verts 0⟩ : VertIdx T) 1 := by
  rw [show pathChain T p = prefixChain T p (Fin.last n) from
    Finset.sum_congr rfl fun s _ ↦ by simp [s.2], boundaryMap_prefixChain]
private lemma range_boundaryMap_eq_ker_sumMap {T : Trellis.{u, v} n A}
    (hS : T.IsSimple) (hR : T.IsReduced) :
    LinearMap.range (boundaryMap T) = LinearMap.ker (sumMap T) := by
  classical
  refine le_antisymm (fun _ ⟨f, hf⟩ ↦ hf ▸ sumMap_boundaryMap T f) fun y hy ↦ ?_
  obtain ⟨r⟩ := T.nonempty_V_zero hS; have := T.subsingleton_V_zero hS
  choose p_v hp_v using fun v : VertIdx T ↦ hR v.1 v.2
  refine ⟨∑ v : VertIdx T, (y v) • prefixChain T (p_v v) v.1, ?_⟩
  have hterm v : Pi.single (⟨v.1, (p_v v).verts v.1⟩ : VertIdx T) (1 : ℚ) -
      Pi.single (⟨0, (p_v v).verts 0⟩ : VertIdx T) 1 =
        ((Pi.single v 1 - Pi.single ⟨0, r⟩ 1 : VertIdx T → ℚ)) := by
    rw [show (⟨v.1, (p_v v).verts v.1⟩ : VertIdx T) = v from by cases v; simp [hp_v],
      Subsingleton.elim ((p_v v).verts 0) r]
  simp only [map_sum, map_smul, boundaryMap_prefixChain, hterm, smul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_smul, show ∑ v : VertIdx T, y v = 0 from hy, zero_smul, sub_zero]
  ext w; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
private lemma finrank_ker_boundaryMap {T : Trellis.{u, v} n A}
    (hS : T.IsSimple) (hR : T.IsReduced) :
    (Module.finrank ℚ (LinearMap.ker (boundaryMap T)) : ℤ) = T.edgeVertexDiff + 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (boundaryMap T)
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumMap T)
  have hfr : Module.finrank ℚ (LinearMap.range (sumMap T)) = 1 := by
    rw [LinearMap.range_eq_top.mpr fun q ↦ let ⟨r⟩ := T.nonempty_V_zero hS
        ⟨Pi.single ⟨0, r⟩ q, by simp [sumMap]⟩, finrank_top, Module.finrank_self]
  rw [hfr, ← range_boundaryMap_eq_ker_sumMap hS hR] at h2
  rw [Module.finrank_fintype_fun_eq_card] at h1 h2
  have hE : Fintype.card (EdgeIdx T) = T.numEdges := by simp [EdgeIdx, Trellis.numEdges]
  have hV : Fintype.card (VertIdx T) = T.numVertices := by simp [VertIdx, Trellis.numVertices]
  simp only [Trellis.edgeVertexDiff]; omega
private lemma path_diff_span_ker {T : Trellis.{u, v} n A} [DecidableEq (EdgeIdx T)]
    (hR : T.IsReduced) {z : EdgeIdx T → ℚ} (hz : z ∈ LinearMap.ker (boundaryMap T)) :
    z ∈ Submodule.span ℚ { x | ∃ p₁ p₂ : T.Path, x = pathChain T p₁ - pathChain T p₂ } := by
  choose rPath hrPath using fun v : VertIdx T ↦ hR v.1 v.2
  have hexEdge (e : EdgeIdx T) : ∃ p : T.Path, pathChain T p - pathChain T (rPath (edgeTgt T e)) =
      prefixChain T (rPath (edgeSrc T e)) e.1.castSucc + Pi.single e 1 -
        prefixChain T (rPath (edgeTgt T e)) e.1.succ := by
    rcases e with ⟨t, ⟨⟨u, w, a⟩, he⟩⟩
    let p₁ := rPath ⟨t.castSucc, u⟩; let p₂ := rPath ⟨t.succ, w⟩
    have hp₁ : p₁.verts t.castSucc = u := hrPath _; have hp₂ : p₂.verts t.succ = w := hrPath _
    let q := Trellis.Path.spliceEdge t p₁ p₂ a (by simpa [hp₁, hp₂] using he); refine ⟨q, ?_⟩
    have hqt : pathEdge q t = ⟨t, ⟨(u, w, a), he⟩⟩ := by
      simp [pathEdge, q, Trellis.Path.spliceEdge, hp₁, hp₂]
    simp only [pathChain, prefixChain, show (Pi.single (⟨t, ⟨(u, w, a), he⟩⟩ : EdgeIdx T) (1 : ℚ) :
        EdgeIdx T → ℚ) = ∑ s : Fin n, if s = t then Pi.single (pathEdge q s) 1 else 0 from by
          simp [hqt], ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have hpe : pathEdge q s = pathEdge p₁ s := by
        simp only [pathEdge, q, Trellis.Path.spliceEdge, Fin.val_castSucc, Fin.val_succ, hlt.ne,
          show s.1 ≤ t.1 from hlt.le, show s.1 < t.1 from hlt, Nat.succ_le_of_lt hlt,
          ↓reduceIte, ↓reduceDIte]
      simp [edgeSrc, p₁, edgeTgt, hpe, hlt.ne, show s.1 < t.1 from hlt,
        show s.1 < t.1 + 1 from by omega]
    · simp [edgeTgt, hqt]
    · have hpe : pathEdge q s = pathEdge p₂ s := by
        simp only [pathEdge, q, Trellis.Path.spliceEdge, Fin.val_castSucc, Fin.val_succ, hgt.ne',
          show ¬ s.1 ≤ t.1 from Fin.not_le.mpr hgt, show ¬ s.1 < t.1 from by omega,
          show ¬ s.1 + 1 ≤ t.1 from by omega, ↓reduceIte, ↓reduceDIte]
      simp [p₂, edgeTgt, hpe, hgt.ne', show ¬ s.1 < t.1 from by omega,
        show ¬ s.1 < t.1 + 1 from by omega]
  choose p_e hp_e using hexEdge
  have hcancel : ∑ e : EdgeIdx T, (z e) • prefixChain T (rPath (edgeSrc T e)) e.1.castSucc =
      ∑ e : EdgeIdx T, (z e) • prefixChain T (rPath (edgeTgt T e)) e.1.succ := by
    let F : VertIdx T → EdgeIdx T → ℚ := fun v ↦ prefixChain T (rPath v) v.1
    have h0 : ∑ v : VertIdx T, (boundaryMap T z v) • F v = 0 := by
      rw [show boundaryMap T z = 0 from hz]; simp
    simp only [F, boundaryMap, LinearMap.sub_apply, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib,
      sum_pushMap_smul] at h0
    exact (sub_eq_zero.mp h0).symm
  have hz_sum : (∑ e : EdgeIdx T, (z e) • Pi.single e (1 : ℚ)) = z := by
    ext e; simp [Finset.sum_apply, Pi.single_apply]
  rw [show z = ∑ e : EdgeIdx T, (z e) • (pathChain T (p_e e) - pathChain T (rPath (edgeTgt T e))) by
    simp only [hp_e, smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hz_sum,
      hcancel]; abel]
  exact Submodule.sum_mem _ fun e _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨p_e e, rPath (edgeTgt T e), rfl⟩)
lemma edgeVertexDiff_le_of_isReduced_isBiproper {C : Set ((i : Fin n) → A i)}
    {T : Trellis.{u, v} n A} {T' : Trellis.{u', v} n A} (hP : T.PresentsCode C)
    (hR : T.IsReduced) (hB : T.IsBiproper) (hP' : T'.PresentsCode C) (hR' : T'.IsReduced) :
    T.edgeVertexDiff ≤ T'.edgeVertexDiff := by
  classical
  let πV t (v' : T'.V t) := projActiveVert hP hP'.2 t ⟨v', hR' t v'⟩
  have hπV_eq (t : Fin (n + 1)) (p' : T'.Path) (p : T.Path) (hw : p.word = p'.word) :
      πV t (p'.verts t) = p.verts t := projActiveVert_eq hP hB hP'.2 rfl hw
  have hπE_mem (t : Fin n) (e' : T'.E t) :
      (πV t.castSucc e'.1.1, πV t.succ e'.1.2.1, e'.1.2.2) ∈ T.E t := by
    obtain ⟨p', hpu, hpw, hpa⟩ := Trellis.Path.throughEdge hR' t e'.2
    obtain ⟨p, hpw_eq⟩ := path_of_word (hP'.2.trans hP.2.symm) p'
    rw [← hpu, hπV_eq t.castSucc p' p hpw_eq, ← hpw, hπV_eq t.succ p' p hpw_eq, ← hpa, ← hpw_eq]
    exact p.edge_mem t
  let πE : EdgeIdx T' → EdgeIdx T := fun ⟨t, e'⟩ ↦
    ⟨t, ⟨(πV t.castSucc e'.1.1, πV t.succ e'.1.2.1, e'.1.2.2), hπE_mem t e'⟩⟩
  let pushEdge := pushMap πE
  let pushVert := pushMap (fun v' : VertIdx T' ↦ (⟨v'.1, πV v'.1 v'.2⟩ : VertIdx T))
  have hcomm (g : EdgeIdx T' → ℚ) : boundaryMap T (pushEdge g) = pushVert (boundaryMap T' g) := by
    simp only [boundaryMap, LinearMap.sub_apply, map_sub, pushEdge, pushVert, pushMap_comp]; rfl
  let pushKer := (pushEdge.comp (LinearMap.ker (boundaryMap T')).subtype).codRestrict
    (LinearMap.ker (boundaryMap T)) fun g ↦ by
      change boundaryMap T (pushEdge g.1) = 0
      rw [hcomm, show boundaryMap T' g.1 = 0 from g.2, map_zero]
  have hpush_path (p' : T'.Path) (p : T.Path) (hw : p.word = p'.word) :
      pushEdge (pathChain T' p') = pathChain T p := by
    simp only [pathChain, map_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show pushEdge (Pi.single (pathEdge p' t) 1) = Pi.single (πE (pathEdge p' t)) 1 from
      pushMap_single _ _]
    congr 1; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (by
      dsimp [πE, pathEdge]; rw [hπV_eq t.castSucc p' p hw, hπV_eq t.succ p' p hw, ← hw])))
  have hsurj : Function.Surjective pushKer := fun ⟨z, hz⟩ ↦ by
    have hsub : Submodule.span ℚ { x | ∃ p₁ p₂ : T.Path, x = pathChain T p₁ - pathChain T p₂ } ≤
        Submodule.map pushEdge (LinearMap.ker (boundaryMap T')) := by
      rw [Submodule.span_le]; rintro _ ⟨p₁, p₂, rfl⟩
      obtain ⟨p'₁, hw₁⟩ := path_of_word (hP.2.trans hP'.2.symm) p₁
      obtain ⟨p'₂, hw₂⟩ := path_of_word (hP.2.trans hP'.2.symm) p₂
      have := T'.subsingleton_V_zero hP'.1; have := T'.subsingleton_V_last hP'.1
      refine ⟨pathChain T' p'₁ - pathChain T' p'₂, ?_, by
        rw [map_sub, hpush_path p'₁ p₁ hw₁.symm, hpush_path p'₂ p₂ hw₂.symm]⟩
      change boundaryMap T' (pathChain T' p'₁ - pathChain T' p'₂) = 0
      rw [map_sub, boundaryMap_pathChain, boundaryMap_pathChain,
        Subsingleton.elim (p'₁.verts 0) (p'₂.verts 0),
        Subsingleton.elim (p'₁.verts (Fin.last n)) (p'₂.verts (Fin.last n)), sub_self]
    obtain ⟨g, hg, hgz⟩ := hsub (path_diff_span_ker hR hz); exact ⟨⟨g, hg⟩, Subtype.ext hgz⟩
  have hle := Int.ofNat_le.mpr (LinearMap.finrank_le_finrank_of_surjective hsurj)
  have h1 := finrank_ker_boundaryMap hP.1 hR; have h2 := finrank_ker_boundaryMap hP'.1 hR'; omega
end CyclicRank

/-- Repaired Theorem 2: any reduced biproper trellis presenting `C` is one-to-one and
simultaneously minimizes layerwise vertices, total vertices, section edges, total edges, and
(among reduced trellises presenting `C`) the cyclic rank `|E| - |V|`. -/
theorem min_of_isReduced_isBiproper {C : Set ((i : Fin n) → A i)} {T : Trellis.{u, v} n A}
    (hP : T.PresentsCode C) (hR : T.IsReduced) (hB : T.IsBiproper) :
    T.IsOneToOne ∧ ∀ (T' : Trellis.{u', v} n A), T'.PresentsCode C →
        (∀ t, Fintype.card (T.V t) ≤ Fintype.card (T'.V t)) ∧ T.numVertices ≤ T'.numVertices ∧
        (∀ t, (T.E t).card ≤ (T'.E t).card) ∧ T.numEdges ≤ T'.numEdges ∧
        (T'.IsReduced → T.edgeVertexDiff ≤ T'.edgeVertexDiff) := by
  refine ⟨isOneToOne_of_isSimple_isRightProper hP.1 hB.1, fun T' hP' ↦ ?_⟩
  have hv := card_vert_le_of_isReduced_isBiproper hP hR hB hP'.2
  have he := card_edge_le_of_isReduced_isBiproper hP hR hB hP'.2
  exact ⟨hv, Finset.sum_le_sum fun t _ ↦ hv t, he, Finset.sum_le_sum fun t _ ↦ he t,
    fun hR' ↦ edgeVertexDiff_le_of_isReduced_isBiproper hP hR hB hP' hR'⟩
end Minimality

/-! ## 5. Repaired Kschischang--Sorokine--Sidorenko Equivalence and Uniqueness -/

section EquivalenceAndUniqueness
theorem isRectangular_of_trellis {n : ℕ} {A : Fin n → Type v} {C : Set ((i : Fin n) → A i)}
    {T : Trellis.{u, v} n A} (hP : T.PresentsCode C) (hB : T.IsBiproper) : IsRectangular C := by
  intro t a b c d hac had hbc; rw [← hP.2, Trellis.mem_code_iff] at hac had hbc ⊢
  obtain ⟨p₁, hp₁⟩ := hac; obtain ⟨p₂, hp₂⟩ := had; obtain ⟨p₃, hp₃⟩ := hbc
  exact ⟨Trellis.Path.splice t p₃ p₂
    ((Trellis.Path.verts_eq_of_isLeftProper hP.1 hB.2 (p₁ := p₁) (p₂ := p₃)
      (by rw [hp₁, hp₃, suffix_join, suffix_join])).symm.trans
    (Trellis.Path.verts_eq_of_isRightProper hP.1 hB.1 (p₁ := p₁) (p₂ := p₂)
      (by rw [hp₁, hp₂, prefix_join, prefix_join]))), by simp [hp₂, hp₃]⟩

private lemma sum_eq_sum_iff_of_le {ι : Type*} [Fintype ι] {f g : ι → ℕ}
    (hle : ∀ i, f i ≤ g i) (hsum : ∑ i, f i = ∑ i, g i) (i : ι) : f i = g i := by
  by_contra hne; have := Finset.sum_lt_sum (fun j _ ↦ hle j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (hle i) hne⟩; omega

/-- Repaired Theorem 1: for a nonempty code `C` over finite alphabets, (1) `C` admits a
reduced biproper trellis presentation iff `C` is rectangular, and (2) any reduced biproper
trellis presenting `C` is minimal across all vertex universes and isomorphic to every minimal
trellis presenting `C`. -/
theorem th2Ksch_equiv_and_unique {n : ℕ} {A : Fin n → Type v} [∀ t, Finite (A t)]
    {C : Set ((i : Fin n) → A i)} (hC : C.Nonempty) :
    ((∃ T : Trellis.{u, v} n A, T.PresentsCode C ∧ T.IsReduced ∧ T.IsBiproper) ↔
      IsRectangular C) ∧
    (∀ (T : Trellis.{u, v} n A), T.PresentsCode C → T.IsReduced → T.IsBiproper →
      T.IsMinimal C ∧
      (∀ (T' : Trellis.{u', v} n A), T'.PresentsCode C → T.numVertices ≤ T'.numVertices) ∧
      (∀ (T' : Trellis.{u', v} n A), T'.IsMinimal C → Nonempty (TrellisIso T T'))) := by
  constructor
  · refine ⟨fun ⟨_, hP, _, hB⟩ ↦ isRectangular_of_trellis hP hB, fun hRect ↦ ?_⟩
    let e : TrellisIso (canonicalTrellis C) ((canonicalTrellis C).liftFin : Trellis.{u, v} n A) :=
      (canonicalTrellis C).liftFinIso
    exact ⟨_, e.presentsCode_iff.mp (canonicalTrellis_presentsCode hC),
      e.isReduced_iff.mp (canonicalTrellis_isReduced C),
      e.isBiproper_iff.mp (canonicalTrellis_isBiproper hRect)⟩
  · intro T hP hR hB
    refine ⟨⟨hP, fun T' hT' ↦ ((min_of_isReduced_isBiproper hP hR hB).2 T' hT').2.1⟩,
      fun T' hT' ↦ ((min_of_isReduced_isBiproper hP hR hB).2 T' hT').2.1, fun T' hT'_min ↦ ?_⟩
    have hT'_pres := hT'_min.1
    have hmin' := (min_of_isReduced_isBiproper hP hR hB).2 T' hT'_pres
    have hcard_ge : T'.numVertices ≤ T.numVertices := by
      let e : TrellisIso T (T.liftFin : Trellis.{u', v} n A) := T.liftFinIso
      have h1 := hT'_min.2 T.liftFin (e.presentsCode_iff.mp hP); have h2 := e.numVertices_eq; omega
    have hcard_eq := sum_eq_sum_iff_of_le hmin'.1 (le_antisymm hmin'.2.1 hcard_ge)
    have hT'_red : T'.IsReduced := fun t v' ↦ by
      classical
      have hle1 := Fintype.card_le_of_surjective _ (projActiveVert_surjective hP hR hB hT'_pres.2 t)
      by_contra hnot
      have hlt : Fintype.card (ActiveVert T' t) < Fintype.card (T'.V t) :=
        Fintype.card_subtype_lt hnot
      rw [hcard_eq t] at hle1; omega
    let πV t v' := projActiveVert hP hT'_pres.2 t ⟨v', hT'_red t v'⟩
    have hπV_bij t : Function.Bijective (πV t) :=
      (Fintype.bijective_iff_surjective_and_card (πV t)).mpr ⟨fun v ↦
        let ⟨⟨v', _⟩, hm⟩ := projActiveVert_surjective hP hR hB hT'_pres.2 t v
        ⟨v', hm⟩, (hcard_eq t).symm⟩
    have hpt s (p' : T'.Path) (p : T.Path) (hw : p.word = p'.word) :
        πV s (p'.verts s) = p.verts s := projActiveVert_eq hP hB hT'_pres.2 rfl hw
    refine ⟨(TrellisIso.mk (fun t ↦ Equiv.ofBijective (πV t) (hπV_bij t)) fun t u' w' a ↦ ?_).symm⟩
    refine ⟨fun he' ↦ ?_, fun he ↦ ?_⟩
    · obtain ⟨p', hpu, hpw, hpa⟩ := Trellis.Path.throughEdge hT'_red t he'
      obtain ⟨p, hpw_eq⟩ := path_of_word (hT'_pres.2.trans hP.2.symm) p'
      change (πV t.castSucc u', πV t.succ w', a) ∈ T.E t
      rw [← hpu, ← hpw, hpt _ p' p hpw_eq, hpt _ p' p hpw_eq, ← hpa, ← hpw_eq]; exact p.edge_mem t
    · obtain ⟨p, hpu, hpw, hpa⟩ := Trellis.Path.throughEdge hR t he
      obtain ⟨p', hp'w⟩ := path_of_word (hP.2.trans hT'_pres.2.symm) p
      have hu' : p'.verts t.castSucc = u' := (hπV_bij _).1 ((hpt _ p' p hp'w.symm).trans hpu)
      have hw' : p'.verts t.succ = w' := (hπV_bij _).1 ((hpt _ p' p hp'w.symm).trans hpw)
      rw [← hu', ← hw', ← hpa, ← congr_fun hp'w t]; exact p'.edge_mem t
end EquivalenceAndUniqueness

/-! ## 6. Relabeling and Twin-Merging Algorithm (`algMerge`) -/

section RelabelAndMerge

/-- Relabels every edge of `T` in section `t` by `f t : A t ≃ B t`. -/
def Trellis.relabel {n : ℕ} {A : Fin n → Type v} {B : Fin n → Type w}
    (T : Trellis.{u, v} n A) (f : ∀ t : Fin n, A t ≃ B t) : Trellis.{u, w} n B where
  V := T.V; fintypeV := T.fintypeV; decEqV := T.decEqV
  E t := (T.E t).map ⟨fun e ↦ (e.1, e.2.1, f t e.2.2), fun ⟨_, _, _⟩ ⟨_, _, _⟩ h ↦ by
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, ha⟩; rw [(f t).injective ha]⟩

namespace Trellis
section RelabelProps
variable {n : ℕ} {A : Fin n → Type v} {B : Fin n → Type w}
  (T : Trellis.{u, v} n A) (f : ∀ t : Fin n, A t ≃ B t)
@[simp] lemma mem_relabel_E {t : Fin n} {u : T.V t.castSucc} {v : T.V t.succ} {b : B t} :
    ((u : (T.relabel f).V t.castSucc), (v : (T.relabel f).V t.succ), b) ∈ (T.relabel f).E t ↔
      (u, v, (f t).symm b) ∈ T.E t := by
  change (u, v, b) ∈ (T.E t).map _ ↔ _; rw [Finset.mem_map]
  exact ⟨fun ⟨⟨_, _, _⟩, he, h⟩ ↦ by
      obtain ⟨rfl, h2⟩ := Prod.mk.inj h; obtain ⟨rfl, h3⟩ := Prod.mk.inj h2
      rw [← h3, (f t).symm_apply_apply]; exact he,
    fun he ↦ ⟨_, he, Prod.ext rfl (Prod.ext rfl ((f t).apply_symm_apply b))⟩⟩
/-- Bijection on paths induced by relabeling edge symbols. -/
def relabelPathEquiv : T.Path ≃ (T.relabel f).Path where
  toFun p := ⟨p.verts, fun t ↦ f t (p.word t),
    fun t ↦ (mem_relabel_E T f).mpr (by simpa using p.edge_mem t)⟩
  invFun q := ⟨q.verts, fun t ↦ (f t).symm (q.word t),
    fun t ↦ (mem_relabel_E T f).mp (q.edge_mem t)⟩
  left_inv _ := by ext <;> simp
  right_inv _ := by ext <;> simp
@[simp] lemma relabel_numVertices : (T.relabel f).numVertices = T.numVertices := rfl
@[simp] lemma relabel_numEdges : (T.relabel f).numEdges = T.numEdges :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.card_map _
@[simp] lemma relabel_isSimple : (T.relabel f).IsSimple ↔ T.IsSimple := Iff.rfl
@[simp] lemma relabel_isReduced : (T.relabel f).IsReduced ↔ T.IsReduced :=
  ⟨fun h t v ↦ let ⟨q, hq⟩ := h t v; ⟨(T.relabelPathEquiv f).symm q, hq⟩,
   fun h t v ↦ let ⟨p, hp⟩ := h t v; ⟨T.relabelPathEquiv f p, hp⟩⟩
@[simp] lemma relabel_isRightProper : (T.relabel f).IsRightProper ↔ T.IsRightProper :=
  ⟨fun h t u w₁ w₂ a h1 h2 ↦ h t u w₁ w₂ (f t a) ((mem_relabel_E T f).mpr (by simpa using h1))
    ((mem_relabel_E T f).mpr (by simpa using h2)), fun h t u w₁ w₂ b h1 h2 ↦
    h t u w₁ w₂ ((f t).symm b) ((mem_relabel_E T f).mp h1) ((mem_relabel_E T f).mp h2)⟩
@[simp] lemma relabel_isLeftProper : (T.relabel f).IsLeftProper ↔ T.IsLeftProper :=
  ⟨fun h t u₁ u₂ v a h1 h2 ↦ h t u₁ u₂ v (f t a) ((mem_relabel_E T f).mpr (by simpa using h1))
    ((mem_relabel_E T f).mpr (by simpa using h2)), fun h t u₁ u₂ v b h1 h2 ↦
    h t u₁ u₂ v ((f t).symm b) ((mem_relabel_E T f).mp h1) ((mem_relabel_E T f).mp h2)⟩
@[simp] lemma relabel_isBiproper : (T.relabel f).IsBiproper ↔ T.IsBiproper := by
  simp only [IsBiproper, relabel_isRightProper, relabel_isLeftProper]
@[simp] lemma relabel_isOneToOne : (T.relabel f).IsOneToOne ↔ T.IsOneToOne :=
  ⟨fun h _ _ hw ↦ (T.relabelPathEquiv f).injective (h (funext fun t ↦ congrArg _ (congr_fun hw t))),
   fun h _ _ hw ↦ (T.relabelPathEquiv f).symm.injective
      (h (funext fun t ↦ congrArg _ (congr_fun hw t)))⟩
lemma relabel_code : (T.relabel f).code = (fun c t ↦ f t (c t)) '' T.code := by
  ext c'; simp only [mem_code_iff, Set.mem_image]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨((T.relabelPathEquiv f).symm q).word, ⟨_, rfl⟩,
      funext fun t ↦ by simp [relabelPathEquiv, ← hq]⟩,
    fun ⟨_, ⟨p, rfl⟩, hc⟩ ↦ ⟨T.relabelPathEquiv f p,
      funext fun t ↦ by simp [relabelPathEquiv, ← hc]⟩⟩
end RelabelProps

section Merge
variable {n : ℕ} {A : Fin n → Type v}
/-- Vertex set after removing `v₂` at layer `t`. -/
def mergeVertex (T : Trellis.{u, v} n A) (t : Fin (n + 1)) (v₂ : T.V t)
    (s : Fin (n + 1)) : Type u := { x : T.V s // ∀ h : s = t, h ▸ x ≠ v₂ }
/-- Quotient projection mapping `v₂` to `v₁` at layer `t`. -/
noncomputable def mergeProj (T : Trellis.{u, v} n A) (t : Fin (n + 1))
    (v₁ v₂ : T.V t) (hne : v₁ ≠ v₂) (s : Fin (n + 1)) (x : T.V s) : mergeVertex T t v₂ s := by
  classical
  exact if h : s = t then
    if hx : h ▸ x = v₂ then ⟨h.symm ▸ v₁, fun h' ↦ by subst h'; simpa using hne⟩
    else ⟨x, fun h' ↦ by subst h'; exact hx⟩
  else ⟨x, fun h' ↦ absurd h' h⟩
/-- One step of twin merging, quotienting `T.V t` by identifying `v₁` and `v₂`. -/
noncomputable def mergeStep (T : Trellis.{u, v} n A) (t : Fin (n + 1))
    (v₁ v₂ : T.V t) (hne : v₁ ≠ v₂) : Trellis.{u, v} n A where
  V := mergeVertex T t v₂
  fintypeV _ := by
    classical
    exact Subtype.fintype _
  decEqV _ := Classical.decEq _
  E s := by
    classical
    exact (T.E s).image (fun e ↦
      (mergeProj T t v₁ v₂ hne s.castSucc e.1, mergeProj T t v₁ v₂ hne s.succ e.2.1, e.2.2))
private lemma mem_mergeStep_E {T : Trellis.{u, v} n A} {t : Fin (n + 1)}
    {v₁ v₂ : T.V t} {hne : v₁ ≠ v₂} {s : Fin n}
    {u : mergeVertex T t v₂ s.castSucc} {w : mergeVertex T t v₂ s.succ} {a : A s} :
    (u, w, a) ∈ (T.mergeStep t v₁ v₂ hne).E s ↔ ∃ u₀ w₀, (u₀, w₀, a) ∈ T.E s ∧
      mergeProj T t v₁ v₂ hne s.castSucc u₀ = u ∧ mergeProj T t v₁ v₂ hne s.succ w₀ = w := by
  classical
  change (u, w, a) ∈ (T.E s).image _ ↔ _; simp only [Finset.mem_image, Prod.mk.injEq]
  exact ⟨fun ⟨⟨u₀, w₀, _⟩, he, h1, h2, rfl⟩ ↦ ⟨u₀, w₀, he, h1, h2⟩,
    fun ⟨u₀, w₀, he, hu, hw⟩ ↦ ⟨(u₀, w₀, a), he, hu, hw, rfl⟩⟩
private lemma mergeProj_of_ne {T : Trellis.{u, v} n A} {t s : Fin (n + 1)}
    {v₁ v₂ : T.V t} {hne : v₁ ≠ v₂} (h : s ≠ t) (x : T.V s) :
    (mergeProj T t v₁ v₂ hne s x).1 = x := by simp [mergeProj, h]
private lemma mergeProj_eq_iff {T : Trellis.{u, v} n A} {t : Fin (n + 1)}
    {v₁ v₂ : T.V t} {hne : v₁ ≠ v₂} {x y : T.V t}
    (h : mergeProj T t v₁ v₂ hne t x = mergeProj T t v₁ v₂ hne t y) :
    x = y ∨ (x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁) := by
  have h1 := congrArg Subtype.val h; by_cases hx : x = v₂ <;> by_cases hy : y = v₂
  · exact Or.inl (hx.trans hy.symm)
  · simp only [mergeProj, ↓reduceDIte, hx, hy] at h1; exact Or.inr (Or.inr ⟨hx, h1.symm⟩)
  · simp only [mergeProj, ↓reduceDIte, hx, hy] at h1; exact Or.inr (Or.inl ⟨h1, hy⟩)
  · exact Or.inl (by simpa [mergeProj, hx, hy] using h1)
private lemma mergeProj_eq_self {T : Trellis.{u, v} n A} {t : Fin (n + 1)}
    {v₁ v₂ : T.V t} {hne : v₁ ≠ v₂} {s : Fin (n + 1)} (y : mergeVertex T t v₂ s) :
    mergeProj T t v₁ v₂ hne s y.1 = y := by
  apply Subtype.ext; by_cases h : s = t <;> simp [mergeProj, h, y.2]
lemma mergeStep_numVertices_lt (T : Trellis.{u, v} n A) (t : Fin (n + 1))
    (v₁ v₂ : T.V t) (hne : v₁ ≠ v₂) : (T.mergeStep t v₁ v₂ hne).numVertices < T.numVertices := by
  classical
  exact Finset.sum_lt_sum (fun s _ ↦ Fintype.card_subtype_le _)
    ⟨t, Finset.mem_univ t, Fintype.card_subtype_lt (fun hv2 ↦ hv2 rfl rfl)⟩
lemma mergeStep_isSimple {T : Trellis.{u, v} n A} (hS : T.IsSimple)
    {t : Fin (n + 1)} {v₁ v₂ : T.V t} (hne : v₁ ≠ v₂) : (T.mergeStep t v₁ v₂ hne).IsSimple := by
  have ht0 : t ≠ 0 := fun h ↦ by
    subst h; exact hne (@Subsingleton.elim _ (T.subsingleton_V_zero hS) _ _)
  have htn : t ≠ Fin.last n := fun h ↦ by
    subst h; exact hne (@Subsingleton.elim _ (T.subsingleton_V_last hS) _ _)
  have hcard s (hs : s ≠ t) : Fintype.card ((T.mergeStep t v₁ v₂ hne).V s) = Fintype.card (T.V s) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ h ↦ absurd h hs)
  exact ⟨(hcard 0 ht0.symm).trans hS.1, (hcard (Fin.last n) htn.symm).trans hS.2⟩
private noncomputable def mergeProjectPath {T : Trellis.{u, v} n A} {t : Fin (n + 1)}
    {v₁ v₂ : T.V t} (hne : v₁ ≠ v₂) (p : T.Path) : (T.mergeStep t v₁ v₂ hne).Path where
  verts s := mergeProj T t v₁ v₂ hne s (p.verts s); word := p.word
  edge_mem s := by
    classical
    exact Finset.mem_image.mpr ⟨_, p.edge_mem s, rfl⟩
lemma mergeStep_isReduced {T : Trellis.{u, v} n A} (hR : T.IsReduced)
    {t : Fin (n + 1)} {v₁ v₂ : T.V t} (hne : v₁ ≠ v₂) : (T.mergeStep t v₁ v₂ hne).IsReduced :=
  fun s y ↦ let ⟨p, hp⟩ := hR s y.1; ⟨mergeProjectPath hne p, by
    dsimp [mergeProjectPath]; rw [hp]; exact mergeProj_eq_self y⟩
private lemma verts_cast {T : Trellis.{u, v} n A} (q : T.Path) {s₁ s₂ : Fin (n + 1)}
    (h : s₁ = s₂) : h ▸ q.verts s₁ = q.verts s₂ := by subst h; rfl
private lemma mergeProj_cast {T : Trellis.{u, v} n A} {t s₁ s₂ : Fin (n + 1)}
    {v₁ v₂ : T.V t} (hne : v₁ ≠ v₂) (h : s₁ = s₂) (x : T.V s₁) (y : mergeVertex T t v₂ s₁)
    (heq : mergeProj T t v₁ v₂ hne s₁ x = y) : mergeProj T t v₁ v₂ hne s₂ (h ▸ x) = h ▸ y := by
  subst h; exact heq
private lemma eqRec_inj {α : Fin (n + 1) → Type u} {s₁ s₂ : Fin (n + 1)} (h : s₁ = s₂)
    {a b : α s₁} (hab : h ▸ a = h ▸ b) : a = b := by subst h; exact hab
private lemma mergeStep_code_aux {T : Trellis.{u, v} n A} {C : Set ((i : Fin n) → A i)}
    (hP : T.PresentsCode C) (hR : T.IsReduced) {t : Fin (n + 1)} {v₁ v₂ : T.V t} (hne : v₁ ≠ v₂)
    (hglue : ∀ (x y : T.V t), ((x = v₁ ∧ y = v₂) ∨ (x = v₂ ∧ y = v₁)) →
      ∀ (p₁ p₂ : T.Path), p₁.verts t = x → p₂.verts t = y →
        joinWord t (prefixWord t p₁.word) (suffixWord t p₂.word) ∈ C) :
    (T.mergeStep t v₁ v₂ hne).code = C := by
  ext c; refine ⟨?_, fun hc ↦ by
    rw [← hP.2] at hc; obtain ⟨p, rfl⟩ := hc; exact ⟨mergeProjectPath hne p, rfl⟩⟩
  rintro ⟨q, rfl⟩
  have ht0 : 0 < t.1 := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain rfl : t = 0 := Fin.ext h0
    exact hne (@Subsingleton.elim _ (T.subsingleton_V_zero hP.1) _ _)
  have htn : t.1 < n := by
    by_contra hn; obtain rfl : t = Fin.last n := Fin.ext (by have := t.2; simp; omega)
    exact hne (@Subsingleton.elim _ (T.subsingleton_V_last hP.1) _ _)
  let k₀ : Fin n := ⟨t.1 - 1, by omega⟩; let k₁ : Fin n := ⟨t.1, htn⟩
  have hk₀ : k₀.succ = t := Fin.ext (by simp [k₀]; omega); have hk₁ : k₁.castSucc = t := Fin.ext rfl
  have hk₀v : k₀.1 = t.1 - 1 := rfl; have hk₁v : k₁.1 = t.1 := rfl
  obtain ⟨u₀, x, hux, hu₀_eq, hx_eq⟩ := mem_mergeStep_E.mp (q.edge_mem k₀)
  obtain ⟨y, w₀, hyw, hy_eq, hw₀_eq⟩ := mem_mergeStep_E.mp (q.edge_mem k₁)
  have hx' := (mergeProj_cast hne hk₀ x _ hx_eq).trans (verts_cast q hk₀)
  have hy' := (mergeProj_cast hne hk₁ y _ hy_eq).trans (verts_cast q hk₁)
  have hproj {s : Fin (n + 1)} (hs : s ≠ t) {z : T.V s}
      (heq : mergeProj T t v₁ v₂ hne s z = q.verts s) : z = (q.verts s).1 := by
    have := congrArg Subtype.val heq; rwa [mergeProj_of_ne hs] at this
  have hu₀ := hproj (Fin.ne_of_val_ne (by rw [Fin.val_castSucc, hk₀v]; omega)) hu₀_eq
  have hw₀ := hproj (Fin.ne_of_val_ne (by rw [Fin.val_succ, hk₁v]; omega)) hw₀_eq
  have hedge (s : Fin n) (hs0 : s.1 + 1 ≠ t.1) (hs1 : s.1 ≠ t.1) :
      ((q.verts s.castSucc).1, (q.verts s.succ).1, q.word s) ∈ T.E s := by
    obtain ⟨u, w, _, hu_eq, hw_eq⟩ := mem_mergeStep_E.mp (q.edge_mem s)
    rwa [← hproj (Fin.ne_of_val_ne hs1) hu_eq, ← hproj (Fin.ne_of_val_ne hs0) hw_eq]
  obtain ⟨rx, hrx⟩ := hR t (hk₀ ▸ x); obtain ⟨ry, hry⟩ := hR t (hk₁ ▸ y)
  let p₁ : T.Path := ⟨fun i ↦ if i.1 < t.1 then (q.verts i).1 else rx.verts i,
    fun s ↦ if s.1 < t.1 then q.word s else rx.word s, fun s ↦ by
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases lt_trichotomy (s.1 + 1) t.1 with hlt | heq | hgt
      · simp only [hlt, show s.1 < t.1 from by omega, ↓reduceIte]
        exact hedge s (by omega) (by omega)
      · obtain rfl : s = k₀ := Fin.ext (by rw [hk₀v]; omega)
        simp only [show k₀.1 < t.1 from by omega, show ¬ k₀.1 + 1 < t.1 from by omega, ↓reduceIte]
        rw [← hu₀, eqRec_inj hk₀ ((verts_cast rx hk₀).trans hrx)]; exact hux
      · simp only [show ¬ s.1 < t.1 from by omega, show ¬ s.1 + 1 < t.1 from by omega, ↓reduceIte]
        exact rx.edge_mem s⟩
  let p₂ : T.Path := ⟨fun i ↦ if i.1 ≤ t.1 then ry.verts i else (q.verts i).1,
    fun s ↦ if s.1 < t.1 then ry.word s else q.word s, fun s ↦ by
      simp only [Fin.val_castSucc, Fin.val_succ]
      rcases lt_trichotomy s.1 t.1 with hlt | heq | hgt
      · simp only [hlt, show s.1 ≤ t.1 from hlt.le, show s.1 + 1 ≤ t.1 from hlt, ↓reduceIte]
        exact ry.edge_mem s
      · obtain rfl : s = k₁ := Fin.ext (by rw [hk₁v]; exact heq)
        simp only [show ¬ k₁.1 < t.1 from by omega, show k₁.1 ≤ t.1 from by omega,
          show ¬ k₁.1 + 1 ≤ t.1 from by omega, ↓reduceIte]
        rw [eqRec_inj hk₁ ((verts_cast ry hk₁).trans hry), ← hw₀]; exact hyw
      · simp only [show ¬ s.1 < t.1 from by omega, show ¬ s.1 ≤ t.1 from by omega,
          show ¬ s.1 + 1 ≤ t.1 from by omega, ↓reduceIte]; exact hedge s (by omega) (by omega)⟩
  have hp1v : p₁.verts t = hk₀ ▸ x := by simp [p₁, hrx]
  have hp2v : p₂.verts t = hk₁ ▸ y := by simp [p₂, hry]
  have hword : joinWord t (prefixWord t p₁.word) (suffixWord t p₂.word) = q.word := by
    funext i; dsimp only [joinWord, prefixWord, suffixWord, p₁, p₂]; split_ifs <;> rfl
  rw [← hword]; rcases mergeProj_eq_iff (hx'.trans hy'.symm) with hxy | hpair
  · rw [← hP.2]; exact ⟨Path.splice t p₁ p₂ (hp1v.trans (hxy.trans hp2v.symm)), by simp⟩
  · exact hglue (hk₀ ▸ x) (hk₁ ▸ y) hpair p₁ p₂ hp1v hp2v
private lemma spliceEdge_word_join {T : Trellis.{u, v} n A} (t : Fin n) (p₁ p₂ : T.Path)
    (a : A t) (he : (p₁.verts t.castSucc, p₂.verts t.succ, a) ∈ T.E t) :
    joinWord t.succ (snocPrefix t (prefixWord t.castSucc p₁.word) a)
      (suffixWord t.succ p₂.word) = (Path.spliceEdge t p₁ p₂ a he).word := by
  funext i; dsimp only [joinWord, snocPrefix, prefixWord, suffixWord, Path.spliceEdge]
  by_cases hit : i = t
  · subst hit; simp
  · have := Fin.val_ne_of_ne hit
    by_cases hlt : i.1 < t.1 <;> simp [hit, hlt, show i.1 < t.1 + 1 ↔ i.1 < t.1 from by omega]
theorem mergeStep_code_of_rightTwins {T : Trellis.{u, v} n A} {C : Set ((i : Fin n) → A i)}
    (hRect : IsRectangular C) (hP : T.PresentsCode C) (hR : T.IsReduced)
    {k : Fin n} {u : T.V k.castSucc} {v₁ v₂ : T.V k.succ} {a : A k} (hne : v₁ ≠ v₂)
    (h1 : (u, v₁, a) ∈ T.E k) (h2 : (u, v₂, a) ∈ T.E k) :
    (T.mergeStep k.succ v₁ v₂ hne).code = C := by
  apply mergeStep_code_aux hP hR hne; intro x y hpair p₁ p₂ hp₁ hp₂
  obtain ⟨ru, hru⟩ := hR k.castSucc u
  have hux : (ru.verts k.castSucc, p₁.verts k.succ, a) ∈ T.E k := by
    rw [hru, hp₁]; rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have huy : (ru.verts k.castSucc, p₂.verts k.succ, a) ∈ T.E k := by
    rw [hru, hp₂]; rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have mkC (p : T.Path) (he : (ru.verts k.castSucc, p.verts k.succ, a) ∈ T.E k) :
      joinWord k.succ (snocPrefix k (prefixWord k.castSucc ru.word) a)
        (suffixWord k.succ p.word) ∈ C := by
    rw [spliceEdge_word_join k ru p a he, ← hP.2]; exact ⟨_, rfl⟩
  exact hRect k.succ _ _ _ _ (mkC p₁ hux) (mkC p₂ huy)
    (by rw [join_prefix_suffix, ← hP.2]; exact ⟨p₁, rfl⟩)
theorem mergeStep_code_of_leftTwins {T : Trellis.{u, v} n A} {C : Set ((i : Fin n) → A i)}
    (hRect : IsRectangular C) (hP : T.PresentsCode C) (hR : T.IsReduced)
    {k : Fin n} {v₁ v₂ : T.V k.castSucc} {w : T.V k.succ} {a : A k} (hne : v₁ ≠ v₂)
    (h1 : (v₁, w, a) ∈ T.E k) (h2 : (v₂, w, a) ∈ T.E k) :
    (T.mergeStep k.castSucc v₁ v₂ hne).code = C := by
  apply mergeStep_code_aux hP hR hne; intro x y hpair p₁ p₂ hp₁ hp₂
  obtain ⟨rw_, hrw⟩ := hR k.succ w
  have hxw : (p₁.verts k.castSucc, rw_.verts k.succ, a) ∈ T.E k := by
    rw [hp₁, hrw]; rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hyw : (p₂.verts k.castSucc, rw_.verts k.succ, a) ∈ T.E k := by
    rw [hp₂, hrw]; rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have mkC (p : T.Path) (he : (p.verts k.castSucc, rw_.verts k.succ, a) ∈ T.E k) :
      joinWord k.castSucc (prefixWord k.castSucc p.word)
        (consSuffix k a (suffixWord k.succ rw_.word)) ∈ C := by
    rw [← join_snoc_eq_join_cons, spliceEdge_word_join k p rw_ a he, ← hP.2]; exact ⟨_, rfl⟩
  exact hRect k.castSucc _ _ _ _ (mkC p₂ hyw)
    (by rw [join_prefix_suffix, ← hP.2]; exact ⟨p₂, rfl⟩) (mkC p₁ hxw)

/-- Twin-merging algorithm (`algMerge`): merges right or left twins until none remain. -/
noncomputable def algMerge (T : Trellis.{u, v} n A) : Trellis.{u, v} n A := by
  classical
  exact if hr : T.HasRightTwins then
    (T.mergeStep hr.choose.succ hr.choose_spec.choose_spec.choose
      hr.choose_spec.choose_spec.choose_spec.choose
      hr.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1).algMerge
  else if hl : T.HasLeftTwins then
    (T.mergeStep hl.choose.castSucc hl.choose_spec.choose hl.choose_spec.choose_spec.choose
      hl.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1).algMerge
  else T
termination_by T.numVertices
decreasing_by all_goals exact mergeStep_numVertices_lt T _ _ _ _
private lemma algMerge_spec (T : Trellis.{u, v} n A) : T.algMerge.IsBiproper ∧
    (∀ {C : Set ((i : Fin n) → A i)}, IsRectangular C → T.PresentsCode C → T.IsReduced →
      T.algMerge.PresentsCode C ∧ T.algMerge.IsReduced) := by
  rw [algMerge]; split_ifs with hr hl
  · have hs := hr.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hstep := algMerge_spec (T.mergeStep hr.choose.succ _ _ hs.1)
    exact ⟨hstep.1, fun hRc hP hR ↦ hstep.2 hRc
      ⟨mergeStep_isSimple hP.1 hs.1, mergeStep_code_of_rightTwins hRc hP hR hs.1 hs.2.1 hs.2.2⟩
      (mergeStep_isReduced hR hs.1)⟩
  · have hs := hl.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    have hstep := algMerge_spec (T.mergeStep hl.choose.castSucc _ _ hs.1)
    exact ⟨hstep.1, fun hRc hP hR ↦ hstep.2 hRc
      ⟨mergeStep_isSimple hP.1 hs.1, mergeStep_code_of_leftTwins hRc hP hR hs.1 hs.2.1 hs.2.2⟩
      (mergeStep_isReduced hR hs.1)⟩
  · exact ⟨T.isBiproper_iff_no_twins.mpr ⟨hr, hl⟩, fun _ hP hR ↦ ⟨hP, hR⟩⟩
termination_by T.numVertices
decreasing_by all_goals exact mergeStep_numVertices_lt T _ _ _ _
theorem algMerge_isBiproper (T : Trellis.{u, v} n A) : T.algMerge.IsBiproper := (algMerge_spec T).1
theorem algMerge_presentsCode_isReduced {T : Trellis.{u, v} n A} {C : Set ((i : Fin n) → A i)}
    (hRect : IsRectangular C) (hP : T.PresentsCode C) (hR : T.IsReduced) :
    T.algMerge.PresentsCode C ∧ T.algMerge.IsReduced := (algMerge_spec T).2 hRect hP hR
theorem algMerge_isMinimal {T : Trellis.{u, v} n A} {C : Set ((i : Fin n) → A i)}
    (hRect : IsRectangular C) (hP : T.PresentsCode C) (hR : T.IsReduced) :
    T.algMerge.IsMinimal C := by
  obtain ⟨hP', hR'⟩ := algMerge_presentsCode_isReduced hRect hP hR
  exact ⟨hP', fun T' hT' ↦
    ((min_of_isReduced_isBiproper hP' hR' (algMerge_isBiproper T)).2 T' hT').2.1⟩

end Merge
end Trellis
end RelabelAndMerge

section PublicApi

/-- Definitional unfolding of `Trellis.numVertices`. -/
theorem Trellis.numVertices_def {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A) :
    T.numVertices = ∑ t : Fin (n + 1), Fintype.card (T.V t) := rfl

/-- Definitional unfolding of `Trellis.numEdges`. -/
theorem Trellis.numEdges_def {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A) :
    T.numEdges = ∑ t : Fin n, (T.E t).card := rfl

/-- Definitional unfolding of `Trellis.edgeVertexDiff`. -/
theorem Trellis.edgeVertexDiff_def {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A) :
    T.edgeVertexDiff = (T.numEdges : ℤ) - (T.numVertices : ℤ) := rfl

/-- Definitional characterization of `Trellis.IsMinimal`. -/
theorem Trellis.IsMinimal_def {n : ℕ} {A : Fin n → Type v} (T : Trellis.{u, v} n A)
    (C : Set ((t : Fin n) → A t)) :
    T.IsMinimal C ↔ T.PresentsCode C ∧
      ∀ (T' : Trellis.{u, v} n A), T'.PresentsCode C → T.numVertices ≤ T'.numVertices :=
  Iff.rfl

/-- Definitional evaluation of `prefixWord`. -/
theorem prefixWord_def {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (c : (i : Fin n) → A i) (i : { i : Fin n // i.1 < t.1 }) :
    prefixWord t c i = c i.1 := rfl

/-- Definitional evaluation of `suffixWord`. -/
theorem suffixWord_def {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (c : (i : Fin n) → A i) (i : { i : Fin n // t.1 ≤ i.1 }) :
    suffixWord t c i = c i.1 := rfl

/-- Definitional evaluation of `joinWord`. -/
theorem joinWord_def {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (p : PrefixWord A t) (f : SuffixWord A t) (i : Fin n) :
    joinWord t p f i = if h : i.1 < t.1 then p ⟨i, h⟩ else f ⟨i, Nat.le_of_not_lt h⟩ := rfl

/-- Evaluation of `joinWord` strictly before the cut `t`. -/
theorem joinWord_of_lt {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (p : PrefixWord A t) (f : SuffixWord A t) {i : Fin n} (h : i.1 < t.1) :
    joinWord t p f i = p ⟨i, h⟩ := dite_eq_left h

/-- Evaluation of `joinWord` at or after the cut `t`. -/
theorem joinWord_of_ge {n : ℕ} {A : Fin n → Type v} (t : Fin (n + 1))
    (p : PrefixWord A t) (f : SuffixWord A t) {i : Fin n} (h : ¬ i.1 < t.1) :
    joinWord t p f i = f ⟨i, Nat.le_of_not_lt h⟩ := dite_eq_right h

/-- Edge-label word of a path formed by `Trellis.Path.spliceEdge`. -/
theorem Trellis.Path.spliceEdge_word {n : ℕ} {A : Fin n → Type v} {T : Trellis.{u, v} n A}
    (t : Fin n) (p₁ p₂ : T.Path) (a : A t)
    (he : (p₁.verts t.castSucc, p₂.verts t.succ, a) ∈ T.E t) (s : Fin n) :
    (Trellis.Path.spliceEdge t p₁ p₂ a he).word s =
      if h : s = t then cast (congrArg A h.symm) a
      else if s.1 < t.1 then p₁.word s else p₂.word s := rfl

end PublicApi

end Papers.arxiv_2410_07897
end
