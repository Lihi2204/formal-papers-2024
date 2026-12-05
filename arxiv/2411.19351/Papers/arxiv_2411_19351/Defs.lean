module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksey Bolotnikov, Anwar Irmatov, "On the
   matching arrangement of a graph, improper weight function problem and its application",
   arXiv:2411.19351, https://arxiv.org/abs/2411.19351. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.BinaryNat
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Geometry.HyperplaneArrangement.MatchingArrangement

import Mathlib.Tactic.FinCases

/-!
# Shared Definitions for Bolotnikov–Irmatov (`arXiv:2411.19351`)

Canonical carriers, encodings, and helper constructions shared across the formalization of
Bolotnikov and Irmatov, *"On the matching arrangement of a graph, improper weight function problem
and its application"* (`arXiv:2411.19351`).

## Main declarations

- **Improper Weight Function Problem (`§3`)**: `RawImproperWeightInstance`,
  `ImproperWeightValid`, `ImproperWeightInstance`, `encodeImproperWeight`,
  `encodeImproperWeight_injective`, `improperWeightLanguage`, `yesWitnessImproperWeight`,
  `noWitnessImproperWeight`.
- **Alternating Weighted Path Problem (`§4`)**: `RawAltWeightedPathInstance`,
  `AltWeightedPathValid`, `AltWeightedPathInstance`, `encodeAltWeightedPath`,
  `encodeAltWeightedPath_injective`, `altWeightedPathLanguage`.
- **Graph & Cryptosystem Carriers (`§2`, `§4`)**: `k3TailGraph`, `k3TailEdgeIdx`,
  `easyKmPairWeight`, `easyKmWeights`, `peelingStep`, `peelingLoop`,
  `BolotnikovIrmatovCryptosystem`.

## Source correspondence

`bolotnikov_irmatov.tex` (`arXiv:2411.19351`, `§2`--`§4`).

## Formalization Notes

None in the shared definitions; repaired reduction and Section 4 parameter/matrix notes are
proved in downstream modules and logged in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_19351

open Computability SimpleGraph

/-! ### 1. Improper Weight Function Problem Instances and Language -/

/-- Raw input data for the Improper Weight Function Problem: a finite simple graph `finGraph`,
a modulus `prime`, a vector dimension `dim`, and a tensor `weights u v c ∈ ZMod prime`. -/
@[ext] structure RawImproperWeightInstance where
  /-- Underlying finite simple graph `⟨n, G⟩ : SimpleGraph.FinGraph`. -/
  finGraph : SimpleGraph.FinGraph
  /-- Modulus `p` (required prime in `ImproperWeightValid`). -/
  prime : ℕ
  /-- Vector space dimension `k` over `F_p`. -/
  dim : ℕ
  /-- Vertex-pair weight tensor `(u, v, c) ↦ W(u, v)_c ∈ ZMod p`. -/
  weights : Fin finGraph.1 → Fin finGraph.1 → Fin dim → ZMod prime

/-- Extensionality for `RawImproperWeightInstance` across equal graph dimensions. -/
theorem RawImproperWeightInstance.ext_heq {I₁ I₂ : RawImproperWeightInstance}
    (hg : I₁.finGraph = I₂.finGraph) (hp : I₁.prime = I₂.prime) (hd : I₁.dim = I₂.dim)
    (hw : HEq I₁.weights I₂.weights) : I₁ = I₂ := by
  cases I₁
  cases I₂
  simp only at hg hp hd hw
  subst hg hp hd
  cases hw
  rfl

/-- Row-major flattened weight table `(u, v, c)` of `I : RawImproperWeightInstance` as natural
numbers in `{0, ..., prime - 1}`. -/
def RawImproperWeightInstance.weightsList (I : RawImproperWeightInstance) : List ℕ :=
  (List.finRange I.finGraph.1).flatMap fun u ↦
    (List.finRange I.finGraph.1).flatMap fun v ↦
      (List.finRange I.dim).map fun c ↦ (I.weights u v c).val

private lemma length_finRange_flatMap_const {α β : Type} (L : List α) (f : α → List β)
    (k : ℕ) (h : ∀ x ∈ L, (f x).length = k) :
    (L.flatMap f).length = L.length * k := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
    rw [h x (by simp), ih (fun y hy ↦ h y (by simp [hy])), add_comm]

/-- Length of `I.weightsList` equals `n * (n * dim)`. -/
@[simp, grind =] theorem RawImproperWeightInstance.length_weightsList
    (I : RawImproperWeightInstance) :
    I.weightsList.length = I.finGraph.1 * (I.finGraph.1 * I.dim) := by
  have h1 : ∀ u ∈ List.finRange I.finGraph.1,
      ((List.finRange I.finGraph.1).flatMap fun v ↦
        (List.finRange I.dim).map fun c ↦ (I.weights u v c).val).length =
        I.finGraph.1 * I.dim := fun u _ ↦ by
    rw [length_finRange_flatMap_const _ _ I.dim (fun v _ ↦ by simp), List.length_finRange]
  rw [weightsList, length_finRange_flatMap_const _ _ (I.finGraph.1 * I.dim) h1,
    List.length_finRange]

private lemma getElem_weightsList_aux (n m k : ℕ) (f : Fin n → Fin m → Fin k → ℕ)
    (u : Fin n) (v : Fin m) (c : Fin k) :
    ((List.finRange n).flatMap fun a ↦
      (List.finRange m).flatMap fun b ↦
        (List.finRange k).map fun d ↦ f a b d)[(u.1 * m + v.1) * k + c.1]'(by
      have hlen : ((List.finRange n).flatMap fun a ↦
          (List.finRange m).flatMap fun b ↦
            (List.finRange k).map fun d ↦ f a b d).length = n * (m * k) := by
        rw [length_finRange_flatMap_const _ _ (m * k) (fun a _ ↦ by
          rw [length_finRange_flatMap_const _ _ k (fun b _ ↦ by simp), List.length_finRange]),
          List.length_finRange]
      rw [hlen]
      have h1 : u.1 * m + v.1 < n * m := by nlinarith [u.2, v.2]
      nlinarith [c.2]) = f u v c := by
  let g : Fin n → List ℕ := fun a ↦
    (List.finRange m).flatMap fun b ↦ (List.finRange k).map fun d ↦ f a b d
  let h : Fin n → Fin m → List ℕ := fun a b ↦ (List.finRange k).map fun d ↦ f a b d
  have hglen : ∀ a, (g a).length = m * k := fun a ↦ by
    rw [show g a = _ from rfl, length_finRange_flatMap_const _ _ k (fun b _ ↦ by simp),
      List.length_finRange]
  have hhlen : ∀ a b, (h a b).length = k := fun a b ↦ by simp [h]
  have hflat : ∀ {α : Type} (L : List α) (φ : α → List ℕ) (Llen : ℕ)
      (hL : ∀ x ∈ L, (φ x).length = Llen) (idx off : ℕ)
      (hidx : idx < L.length) (hoff : off < Llen),
      (L.flatMap φ)[idx * Llen + off]'(by
        rw [length_finRange_flatMap_const L φ Llen hL]
        nlinarith) =
        (φ (L[idx]'hidx))[off]'(by rw [hL _ (List.getElem_mem hidx)]; exact hoff) := by
    intro α L φ Llen hL idx off hidx hoff
    induction L generalizing idx with
    | nil => cases hidx
    | cons x xs ih =>
      cases idx with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hL x (by simp)]; exact hoff)]
      | succ idx' =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hL x (by simp)]; nlinarith)]
        have hsub : (idx' + 1) * Llen + off - (φ x).length = idx' * Llen + off := by
          rw [hL x (by simp), Nat.add_one_mul]; omega
        simp only [hsub]
        exact ih (fun y hy ↦ hL y (List.mem_cons_of_mem x hy)) idx' (Nat.lt_of_succ_lt_succ hidx)
  have hv_mul : (v.1 + 1) * k ≤ m * k := Nat.mul_le_mul_right k v.2
  rw [Nat.add_one_mul] at hv_mul
  have hlt1 : v.1 * k + c.1 < m * k := by omega
  have hu_mul : (u.1 + 1) * (m * k) ≤ n * (m * k) := Nat.mul_le_mul_right (m * k) u.2
  rw [Nat.add_one_mul] at hu_mul
  have hlt2 : u.1 * (m * k) + (v.1 * k + c.1) < n * (m * k) := by omega
  have h1 := hflat (List.finRange n) g (m * k) (fun a _ ↦ hglen a) u.1 (v.1 * k + c.1)
    (by simp) hlt1
  have h2 := hflat (List.finRange m) (h u) k (fun b _ ↦ hhlen u b) v.1 c.1
    (by simp) c.2
  have hu_idx : (List.finRange n)[u.1]'(by simp) = u := by simp
  have hv_idx : (List.finRange m)[v.1]'(by simp) = v := by simp
  have hidx_eq : (u.1 * m + v.1) * k + c.1 = u.1 * (m * k) + (v.1 * k + c.1) := by ring
  have h1' : ((List.finRange n).flatMap g)[u.1 * (m * k) + (v.1 * k + c.1)]'(by
      rw [length_finRange_flatMap_const _ _ (m * k) (fun a _ ↦ hglen a), List.length_finRange]
      exact hlt2) = (g u)[v.1 * k + c.1]'(by rw [hglen u]; exact hlt1) := by
    simpa [hu_idx] using h1
  have h2' : (g u)[v.1 * k + c.1]'(by rw [hglen u]; exact hlt1) = f u v c := by
    simpa [g, h, hv_idx] using h2
  simp_rw [hidx_eq]
  exact h1'.trans h2'

/-- Reading `I.weightsList` at flattened index `(u * n + v) * dim + c` recovers
`(I.weights u v c).val`. -/
theorem RawImproperWeightInstance.getD_weightsList (I : RawImproperWeightInstance)
    (u v : Fin I.finGraph.1) (c : Fin I.dim) :
    I.weightsList.getD ((u.1 * I.finGraph.1 + v.1) * I.dim + c.1) 0 =
      (I.weights u v c).val := by
  have hlt : (u.1 * I.finGraph.1 + v.1) * I.dim + c.1 < I.weightsList.length := by
    rw [length_weightsList]
    have h1 : u.1 * I.finGraph.1 + v.1 < I.finGraph.1 * I.finGraph.1 := by nlinarith [u.2, v.2]
    nlinarith [c.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact getElem_weightsList_aux I.finGraph.1 I.finGraph.1 I.dim
    (fun a b d ↦ (I.weights a b d).val) u v c

/-- Canonical validity predicate for an Improper Weight Function Problem instance:
`prime` is prime, the graph has no isolated vertices, and `weights` is symmetric and vanishes
outside graph edges. -/
def ImproperWeightValid (I : RawImproperWeightInstance) : Prop :=
  I.prime.Prime ∧
  (∀ v : Fin I.finGraph.1, ∃ w, I.finGraph.2.Adj v w) ∧
  (∀ u v c, I.weights u v c = I.weights v u c) ∧
  (∀ u v c, ¬ I.finGraph.2.Adj u v → I.weights u v c = 0)

lemma improperWeightValid_def (I : RawImproperWeightInstance) :
    ImproperWeightValid I ↔
      I.prime.Prime ∧
      (∀ v : Fin I.finGraph.1, ∃ w, I.finGraph.2.Adj v w) ∧
      (∀ u v c, I.weights u v c = I.weights v u c) ∧
      (∀ u v c, ¬ I.finGraph.2.Adj u v → I.weights u v c = 0) := by
  rfl

@[simp, grind =] theorem improperWeightValid_iff {I : RawImproperWeightInstance} :
    ImproperWeightValid I ↔
      I.prime.Prime ∧
      (∀ v : Fin I.finGraph.1, ∃ w, I.finGraph.2.Adj v w) ∧
      (∀ u v c, I.weights u v c = I.weights v u c) ∧
      (∀ u v c, ¬ I.finGraph.2.Adj u v → I.weights u v c = 0) := by
  rfl

/-- Canonical subtype carrier for instances of the Improper Weight Function Problem. -/
abbrev ImproperWeightInstance : Type :=
  {I : RawImproperWeightInstance // ImproperWeightValid I}

/-- The prime modulus of `I : ImproperWeightInstance` is prime. -/
theorem ImproperWeightInstance.prime_prime (I : ImproperWeightInstance) : I.1.prime.Prime :=
  (improperWeightValid_iff.mp I.2).1

/-- `I.1.finGraph.2` has no isolated vertices. -/
theorem ImproperWeightInstance.no_isolated (I : ImproperWeightInstance) (v : Fin I.1.finGraph.1) :
    ∃ w, I.1.finGraph.2.Adj v w :=
  (improperWeightValid_iff.mp I.2).2.1 v

/-- Symmetry of the vertex-pair weight tensor of `I : ImproperWeightInstance`. -/
theorem ImproperWeightInstance.weights_symm (I : ImproperWeightInstance)
    (u v : Fin I.1.finGraph.1) (c : Fin I.1.dim) :
    I.1.weights u v c = I.1.weights v u c :=
  (improperWeightValid_iff.mp I.2).2.2.1 u v c

/-- Non-edges carry zero weight in `I : ImproperWeightInstance`. -/
theorem ImproperWeightInstance.weights_zero_of_not_adj (I : ImproperWeightInstance)
    {u v : Fin I.1.finGraph.1} (h : ¬ I.1.finGraph.2.Adj u v) (c : Fin I.1.dim) :
    I.1.weights u v c = 0 :=
  (improperWeightValid_iff.mp I.2).2.2.2 u v c h

/-- Edge weight function `G.edgeSet → (Fin k → ZMod p)` extracted from `I : ImproperWeightInstance`
via `Sym2.lift`. -/
def ImproperWeightInstance.edgeWeight (I : ImproperWeightInstance) :
    I.1.finGraph.2.edgeSet → (Fin I.1.dim → ZMod I.1.prime) :=
  fun e c ↦ Sym2.lift ⟨fun u v ↦ I.1.weights u v c, fun u v ↦ I.weights_symm u v c⟩ e.1

lemma ImproperWeightInstance.edgeWeight_def (I : ImproperWeightInstance)
    (e : I.1.finGraph.2.edgeSet) (c : Fin I.1.dim) :
    I.edgeWeight e c =
      Sym2.lift ⟨fun u v ↦ I.1.weights u v c, fun u v ↦ I.weights_symm u v c⟩ e.1 := by
  rfl

/-- Evaluation of `I.edgeWeight` on an edge `⟨s(u, v), h⟩`. -/
@[simp, grind =] theorem ImproperWeightInstance.edgeWeight_mk (I : ImproperWeightInstance)
    {u v : Fin I.1.finGraph.1} (h : I.1.finGraph.2.Adj u v) (c : Fin I.1.dim) :
    I.edgeWeight ⟨s(u, v), h⟩ c = I.1.weights u v c := by
  rfl

private lemma encodeProdList_inj {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (ha : Function.Injective ea) (hb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  have hsplit : ∀ {l₁ l₂ : List αΓ} {r₁ r₂ : List βΓ},
      l₁.map Sum.inl ++ r₁.map Sum.inr = l₂.map Sum.inl ++ r₂.map Sum.inr →
      l₁ = l₂ ∧ r₁ = r₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ r₁ r₂ h
      cases l₂ with
      | nil => exact ⟨rfl, List.map_injective_iff.mpr Sum.inr_injective (by simpa using h)⟩
      | cons x xs =>
        have h0 := congrArg List.head? h
        cases r₁ with
        | nil => simp at h0
        | cons y ys => simp at h0
    | cons a as ih =>
      intro l₂ r₁ r₂ h
      cases l₂ with
      | nil =>
        have h0 := congrArg List.head? h
        cases r₂ with
        | nil => simp at h0
        | cons y ys => simp at h0
      | cons b bs =>
        simp only [List.map_cons, List.cons_append, List.cons.injEq, Sum.inl.injEq] at h
        obtain ⟨rfl, htail⟩ := h
        obtain ⟨hl, hr⟩ := ih htail
        exact ⟨congrArg (a :: ·) hl, hr⟩
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [encodeProdList_apply] at h
  obtain ⟨h1, h2⟩ := hsplit h
  exact Prod.ext (ha h1) (hb h2)

/-- Canonical prefix-free finite-alphabet encoding of `ImproperWeightInstance`: row-major graph
adjacency (`encodeFinGraph`), binary modulus (`encodeBinaryNat`), unary dimension (`unaryUnit`), and
prefix-free binary weight list (`encodeBinaryNatList`). -/
noncomputable def encodeImproperWeight (I : ImproperWeightInstance) :
    List (Bool ⊕ (Bool ⊕ (Unit ⊕ Bool))) :=
  encodeProdList SimpleGraph.encodeFinGraph
    (encodeProdList encodeBinaryNat (encodeProdList unaryUnit encodeBinaryNatList))
    (I.1.finGraph, (I.1.prime, (I.1.dim, I.1.weightsList)))

lemma encodeImproperWeight_def (I : ImproperWeightInstance) :
    encodeImproperWeight I =
      encodeProdList SimpleGraph.encodeFinGraph
        (encodeProdList encodeBinaryNat (encodeProdList unaryUnit encodeBinaryNatList))
        (I.1.finGraph, (I.1.prime, (I.1.dim, I.1.weightsList))) := by
  rfl

/-- `encodeImproperWeight` is injective on `ImproperWeightInstance`. -/
theorem encodeImproperWeight_injective : Function.Injective encodeImproperWeight := by
  have hunary : Function.Injective unaryUnit := fun a b h ↦ by
    simpa [length_unaryUnit] using congrArg List.length h
  have henc := encodeProdList_inj SimpleGraph.encodeFinGraph_injective
    (encodeProdList_inj encodeBinaryNat_injective
      (encodeProdList_inj hunary encodeBinaryNatList_injective))
  intro I₁ I₂ h
  have hp := henc h
  rcases Prod.ext_iff.mp hp with ⟨hg, hp2⟩
  rcases Prod.ext_iff.mp hp2 with ⟨hpr, hp3⟩
  rcases Prod.ext_iff.mp hp3 with ⟨hd, hwl⟩
  refine Subtype.ext (RawImproperWeightInstance.ext_heq hg hpr hd ?_)
  rcases I₁ with ⟨⟨g₁, p₁, d₁, w₁⟩, v₁⟩
  rcases I₂ with ⟨⟨g₂, p₂, d₂, w₂⟩, v₂⟩
  dsimp only at hg hpr hd hwl
  subst hg hpr hd
  refine heq_of_eq (funext fun u ↦ funext fun v ↦ funext fun c ↦ ?_)
  let _ : NeZero p₁ := ⟨(improperWeightValid_iff.mp v₁).1.ne_zero⟩
  apply ZMod.val_injective
  have hg1 := RawImproperWeightInstance.getD_weightsList ⟨g₁, p₁, d₁, w₁⟩ u v c
  have hg2 := RawImproperWeightInstance.getD_weightsList ⟨g₁, p₁, d₁, w₂⟩ u v c
  dsimp only at hg1 hg2
  rw [← hg1, ← hg2, hwl]

/-- The decision language of improper weight function instances: `(G, p, k, W)` admits a matching
sequence with alternating edge sum `0 ∈ (ZMod p)^k`. -/
def improperWeightLanguage : Set ImproperWeightInstance :=
  {I | I.1.finGraph.2.IsImproperWeightFn I.edgeWeight}

lemma improperWeightLanguage_def :
    improperWeightLanguage =
      {I : ImproperWeightInstance | I.1.finGraph.2.IsImproperWeightFn I.edgeWeight} := by
  rfl

@[simp, grind =] theorem mem_improperWeightLanguage_iff {I : ImproperWeightInstance} :
    I ∈ improperWeightLanguage ↔ I.1.finGraph.2.IsImproperWeightFn I.edgeWeight := by
  rfl

/-- Concrete yes-instance of `improperWeightLanguage`: `K₂` with modulus `p = 3`, dimension `k = 1`,
and all-zero weights. -/
@[expose] def yesWitnessImproperWeight : ImproperWeightInstance :=
  ⟨⟨⟨2, ⊤⟩, 3, 1, fun _ _ _ ↦ 0⟩,
    improperWeightValid_iff.mpr ⟨by decide, fun v ↦ ⟨1 - v, by fin_cases v <;> decide⟩,
      fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩⟩

@[simp] theorem yesWitnessImproperWeight_prime : yesWitnessImproperWeight.1.prime = 3 := rfl

@[simp] theorem yesWitnessImproperWeight_dim : yesWitnessImproperWeight.1.dim = 1 := rfl

/-- Concrete no-instance of `improperWeightLanguage`: `K₂` with modulus `p = 3`, dimension `k = 1`,
and edge weight `1`. -/
@[expose] def noWitnessImproperWeight : ImproperWeightInstance :=
  ⟨⟨⟨2, ⊤⟩, 3, 1, fun u v _ ↦ if u = v then 0 else 1⟩,
    improperWeightValid_iff.mpr ⟨by decide, fun v ↦ ⟨1 - v, by fin_cases v <;> decide⟩,
      fun u v _ ↦ by fin_cases u <;> fin_cases v <;> rfl,
      fun u v _ h ↦ by
        have huv : u = v := by
          by_contra hne
          exact h hne
        simp [huv]⟩⟩

/-- `yesWitnessImproperWeight` lies in `improperWeightLanguage`. -/
theorem yesWitnessImproperWeight_mem : yesWitnessImproperWeight ∈ improperWeightLanguage := by
  rw [mem_improperWeightLanguage_iff, isImproperWeightFn_iff]
  have hdim : yesWitnessImproperWeight.1.finGraph.1 = 2 := rfl
  let u₀ : Fin yesWitnessImproperWeight.1.finGraph.1 := ⟨0, by omega⟩
  let v₀ : Fin yesWitnessImproperWeight.1.finGraph.1 := ⟨1, by omega⟩
  have hne : u₀ ≠ v₀ := Fin.ne_of_val_ne (by dsimp only [u₀, v₀]; omega)
  have hadj : yesWitnessImproperWeight.1.finGraph.2.Adj u₀ v₀ := by
    dsimp only [yesWitnessImproperWeight]
    exact hne
  let w : yesWitnessImproperWeight.1.finGraph.2.Walk u₀ v₀ := Walk.cons hadj Walk.nil
  refine ⟨w.edgeSeq, IsMatchingSequence.of_isPath (by simp [w, Walk.isPath_def, hne])
    (by simp [w]), ?_⟩
  rw [Walk.edgeSeq_cons, Walk.edgeSeq_nil, altEdgeSum_singleton]
  ext c
  rw [ImproperWeightInstance.edgeWeight_mk]
  rfl

/-- `noWitnessImproperWeight` does not lie in `improperWeightLanguage`. -/
theorem noWitnessImproperWeight_notMem : noWitnessImproperWeight ∉ improperWeightLanguage := by
  rw [mem_improperWeightLanguage_iff, isImproperWeightFn_iff]
  rintro ⟨es, hes, h0⟩
  have hsub : ∀ e₁ e₂ : noWitnessImproperWeight.1.finGraph.2.edgeSet, e₁ = e₂ := by
    rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    refine Subtype.ext ?_
    refine Sym2.ind (fun a b ha ↦ Sym2.ind (fun c d hc ↦ ?_) e₂ h₂) e₁ h₁
    have hab : a.1 ≠ b.1 :=
      fun h ↦ noWitnessImproperWeight.1.finGraph.2.ne_of_adj ha (Fin.ext h)
    have hcd : c.1 ≠ d.1 :=
      fun h ↦ noWitnessImproperWeight.1.finGraph.2.ne_of_adj hc (Fin.ext h)
    have ha2 : a.1 < 2 := a.2
    have hb2 : b.1 < 2 := b.2
    have hc2 : c.1 < 2 := c.2
    have hd2 : d.1 < 2 := d.2
    have hcase : (a.1 = c.1 ∧ b.1 = d.1) ∨ (a.1 = d.1 ∧ b.1 = c.1) := by omega
    dsimp only
    rcases hcase with ⟨hac, hbd⟩ | ⟨had, hbc⟩
    · rw [Fin.ext hac, Fin.ext hbd]
    · rw [Fin.ext had, Fin.ext hbc, Sym2.eq_swap]
  have he_len : ∃ e, es = [e] := by
    rcases es with _ | ⟨e, _ | ⟨e', tl⟩⟩
    · exact (hes.ne_nil rfl).elim
    · exact ⟨e, rfl⟩
    · have hnd := hes.nodup
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      exact (hnd.1.1 (hsub e e')).elim
  obtain ⟨e, rfl⟩ := he_len
  rw [altEdgeSum_singleton] at h0
  have hc := congrFun h0 (0 : Fin 1)
  have hval : noWitnessImproperWeight.edgeWeight e (0 : Fin 1) = (1 : ZMod 3) := by
    rcases e with ⟨e, he⟩
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    have hne : a ≠ b := noWitnessImproperWeight.1.finGraph.2.ne_of_adj hab
    rw [ImproperWeightInstance.edgeWeight_mk noWitnessImproperWeight hab (0 : Fin 1)]
    have h01 : noWitnessImproperWeight.1.weights a b (0 : Fin 1) =
        if a = b then (0 : ZMod 3) else 1 := rfl
    rw [h01, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)]
  rw [hval] at hc
  change (1 : ZMod 3) = 0 at hc
  exact absurd hc (by decide)

/-! ### 2. Alternating Weighted Path Problem Instances and Language (`§4`) -/

/-- Raw input data for the Alternating Weighted Path Problem: an improper-weight base `(G, p, k, W)`
together with a target vector `target : Fin k → ZMod p`. -/
@[ext] structure RawAltWeightedPathInstance where
  /-- Base instance `(G, p, k, W)`. -/
  base : RawImproperWeightInstance
  /-- Target alternating weight vector `a ∈ (ZMod p)^k`. -/
  target : Fin base.dim → ZMod base.prime

/-- Extensionality for `RawAltWeightedPathInstance` across equal base parameters. -/
theorem RawAltWeightedPathInstance.ext_heq {I₁ I₂ : RawAltWeightedPathInstance}
    (hb : I₁.base = I₂.base) (ht : HEq I₁.target I₂.target) : I₁ = I₂ := by
  cases I₁
  cases I₂
  simp only at hb ht
  subst hb
  cases ht
  rfl

/-- Canonical validity predicate for `RawAltWeightedPathInstance`. -/
def AltWeightedPathValid (I : RawAltWeightedPathInstance) : Prop :=
  ImproperWeightValid I.base

lemma altWeightedPathValid_def (I : RawAltWeightedPathInstance) :
    AltWeightedPathValid I ↔ ImproperWeightValid I.base := by
  rfl

@[simp, grind =] theorem altWeightedPathValid_iff {I : RawAltWeightedPathInstance} :
    AltWeightedPathValid I ↔ ImproperWeightValid I.base := by
  rfl

/-- Canonical subtype carrier for the Alternating Weighted Path Problem. -/
abbrev AltWeightedPathInstance : Type :=
  {I : RawAltWeightedPathInstance // AltWeightedPathValid I}

/-- Extracts the valid `ImproperWeightInstance` underlying `I : AltWeightedPathInstance`. -/
@[expose] def AltWeightedPathInstance.toImproper (I : AltWeightedPathInstance) :
    ImproperWeightInstance :=
  ⟨I.1.base, altWeightedPathValid_iff.mp I.2⟩

lemma AltWeightedPathInstance.toImproper_def (I : AltWeightedPathInstance) :
    I.toImproper = ⟨I.1.base, altWeightedPathValid_iff.mp I.2⟩ := by
  rfl

@[simp, grind =] theorem AltWeightedPathInstance.toImproper_val (I : AltWeightedPathInstance) :
    I.toImproper.1 = I.1.base := by
  rfl

/-- Flattened target vector `(a₁, ..., a_k)` as natural numbers in `{0, ..., prime - 1}`. -/
def RawAltWeightedPathInstance.targetList (I : RawAltWeightedPathInstance) : List ℕ :=
  (List.finRange I.base.dim).map fun c ↦ (I.target c).val

@[simp, grind =] theorem RawAltWeightedPathInstance.length_targetList
    (I : RawAltWeightedPathInstance) : I.targetList.length = I.base.dim := by
  simp [targetList]

/-- Reading `I.targetList` at coordinate `c` recovers `(I.target c).val`. -/
theorem RawAltWeightedPathInstance.getD_targetList (I : RawAltWeightedPathInstance)
    (c : Fin I.base.dim) : I.targetList.getD c.1 0 = (I.target c).val := by
  have hlt : c.1 < I.targetList.length := by simp [c.2]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp [targetList]

/-- Canonical finite-alphabet encoding of `AltWeightedPathInstance`. -/
noncomputable def encodeAltWeightedPath (I : AltWeightedPathInstance) :
    List ((Bool ⊕ (Bool ⊕ (Unit ⊕ Bool))) ⊕ Bool) :=
  encodeProdList encodeImproperWeight encodeBinaryNatList (I.toImproper, I.1.targetList)

lemma encodeAltWeightedPath_def (I : AltWeightedPathInstance) :
    encodeAltWeightedPath I =
      encodeProdList encodeImproperWeight encodeBinaryNatList (I.toImproper, I.1.targetList) := by
  rfl

/-- `encodeAltWeightedPath` is injective on `AltWeightedPathInstance`. -/
theorem encodeAltWeightedPath_injective : Function.Injective encodeAltWeightedPath := by
  have henc := encodeProdList_inj encodeImproperWeight_injective encodeBinaryNatList_injective
  intro I₁ I₂ h
  have hp := henc h
  rcases Prod.ext_iff.mp hp with ⟨hbsub, htl⟩
  have hb : I₁.1.base = I₂.1.base := congrArg (fun x : ImproperWeightInstance ↦ x.1) hbsub
  refine Subtype.ext (RawAltWeightedPathInstance.ext_heq hb ?_)
  rcases I₁ with ⟨⟨b₁, t₁⟩, v₁⟩
  rcases I₂ with ⟨⟨b₂, t₂⟩, v₂⟩
  dsimp only at hb htl
  subst hb
  refine heq_of_eq (funext fun c ↦ ?_)
  let _ : NeZero b₁.prime :=
    ⟨(improperWeightValid_iff.mp (altWeightedPathValid_iff.mp v₁)).1.ne_zero⟩
  apply ZMod.val_injective
  have hg1 := RawAltWeightedPathInstance.getD_targetList ⟨b₁, t₁⟩ c
  have hg2 := RawAltWeightedPathInstance.getD_targetList ⟨b₁, t₂⟩ c
  dsimp only at hg1 hg2
  rw [← hg1, ← hg2, htl]

/-- The Alternating Weighted Path decision language: `(G, p, k, W, a)` admits a matching sequence
with alternating edge sum equal to `a`. -/
def altWeightedPathLanguage : Set AltWeightedPathInstance :=
  {I | ∃ es : List I.1.base.finGraph.2.edgeSet,
    I.1.base.finGraph.2.IsMatchingSequence es ∧
    altEdgeSum I.toImproper.edgeWeight es = I.1.target}

lemma altWeightedPathLanguage_def :
    altWeightedPathLanguage =
      {I : AltWeightedPathInstance | ∃ es : List I.1.base.finGraph.2.edgeSet,
        I.1.base.finGraph.2.IsMatchingSequence es ∧
        altEdgeSum I.toImproper.edgeWeight es = I.1.target} := by
  rfl

@[simp, grind =] theorem mem_altWeightedPathLanguage_iff {I : AltWeightedPathInstance} :
    I ∈ altWeightedPathLanguage ↔
      ∃ es : List I.1.base.finGraph.2.edgeSet,
        I.1.base.finGraph.2.IsMatchingSequence es ∧
        altEdgeSum I.toImproper.edgeWeight es = I.1.target := by
  rfl

/-! ### 3. `K₃` with Tail (`§2` Prop. 2) and Cryptosystem Carriers (`§4`) -/

/-- Simple graph formed by a triangle `K₃` on vertices `{0, 1, 2}` glued at vertex `2` to a tail
path `2 — 3 — ... — (t + 2)` of `t` edges (`t + 3` vertices and `t + 3` edges total). -/
def k3TailGraph (t : ℕ) : SimpleGraph (Fin (t + 3)) where
  Adj u v :=
    (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
    (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hu, hv, hne⟩ | ⟨hu, hv, hadj⟩
    · exact Or.inl ⟨hv, hu, hne.symm⟩
    · exact Or.inr ⟨hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨_, _, hne⟩ | ⟨_, _, hadj⟩
    · exact hne rfl
    · omega⟩

instance (t : ℕ) : DecidableRel (k3TailGraph t).Adj := fun u v ↦
  inferInstanceAs (Decidable ((u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
    (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1))))

@[simp, grind =] theorem k3TailGraph_adj_iff (t : ℕ) (u v : Fin (t + 3)) :
    (k3TailGraph t).Adj u v ↔
      (u.1 < 3 ∧ v.1 < 3 ∧ u ≠ v) ∨
      (2 ≤ u.1 ∧ 2 ≤ v.1 ∧ (u.1 + 1 = v.1 ∨ v.1 + 1 = u.1)) := by
  rfl

/-- Canonical edge indexing `(k3TailGraph t).edgeSet ≃ Fin (t + 3)` following Figure 2:
`0 ↦ s(0, 2)` (`e₁`), `1 ↦ s(1, 2)` (`e₂`), `2 ↦ s(0, 1)` (`e₃`), and `k + 3 ↦ s(k + 2, k + 3)`
(`e_{k+4}`) for `k < t`. -/
noncomputable def k3TailEdgeIdx (t : ℕ) : (k3TailGraph t).edgeSet ≃ Fin (t + 3) where
  toFun e :=
    Sym2.lift ⟨fun u v ↦
      let a := min u.1 v.1
      let b := max u.1 v.1
      if a = 0 ∧ b = 2 then ⟨0, by omega⟩
      else if a = 1 ∧ b = 2 then ⟨1, by omega⟩
      else if a = 0 ∧ b = 1 then ⟨2, by omega⟩
      else ⟨min (a + 1) (t + 2), by omega⟩,
      fun u v ↦ by simp only [min_comm u.1 v.1, max_comm u.1 v.1]⟩ e.1
  invFun i :=
    match i with
    | ⟨0, h⟩ => ⟨s((⟨0, h⟩ : Fin (t + 3)), ⟨2, by omega⟩), by
      rw [mem_edgeSet, k3TailGraph_adj_iff]
      exact Or.inl ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩⟩
    | ⟨1, h⟩ => ⟨s((⟨1, h⟩ : Fin (t + 3)), ⟨2, by omega⟩), by
      rw [mem_edgeSet, k3TailGraph_adj_iff]
      exact Or.inl ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩⟩
    | ⟨2, h⟩ => ⟨s((⟨0, by omega⟩ : Fin (t + 3)), ⟨1, by omega⟩), by
      rw [mem_edgeSet, k3TailGraph_adj_iff]
      exact Or.inl ⟨by simp, by simp, Fin.ne_of_val_ne (by simp)⟩⟩
    | ⟨k + 3, h⟩ =>
      ⟨s((⟨k + 2, by omega⟩ : Fin (t + 3)), ⟨k + 3, h⟩), by
        rw [mem_edgeSet, k3TailGraph_adj_iff]
        exact Or.inr ⟨by simp, by simp, Or.inl rfl⟩⟩
  left_inv e := by
    rcases e with ⟨e, he⟩
    refine Subtype.ext ?_
    refine Sym2.ind (fun u v ↦ ?_) e he
    intro hadj
    rw [mem_edgeSet, k3TailGraph_adj_iff] at hadj
    simp only [Sym2.lift_mk]
    rcases hadj with ⟨hu, hv, hne⟩ | ⟨hu, hv, hadj⟩
    · have hne' : u.1 ≠ v.1 := fun h ↦ hne (Fin.ext h)
      have ha : min u.1 v.1 = 0 ∧ max u.1 v.1 = 2 ∨
          min u.1 v.1 = 1 ∧ max u.1 v.1 = 2 ∨
          min u.1 v.1 = 0 ∧ max u.1 v.1 = 1 := by omega
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hcond : (min u.1 v.1 = 0 ∧ max u.1 v.1 = 2) := ⟨h1, h2⟩
        simp only [hcond, and_self, ↓reduceIte]
        change s((⟨0, _⟩ : Fin (t + 3)), ⟨2, _⟩) = s(u, v)
        rcases le_total u.1 v.1 with huv | hvu
        · have hmn := min_eq_left huv; have hmx := max_eq_right huv
          rw [show u = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega),
            show v = ⟨2, by omega⟩ from Fin.ext (by dsimp only; omega)]
        · have hmn := min_eq_right hvu; have hmx := max_eq_left hvu
          rw [show v = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega),
            show u = ⟨2, by omega⟩ from Fin.ext (by dsimp only; omega), Sym2.eq_swap]
      · have hc1 : ¬ (min u.1 v.1 = 0 ∧ max u.1 v.1 = 2) := by omega
        have hc2 : (min u.1 v.1 = 1 ∧ max u.1 v.1 = 2) := ⟨h1, h2⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ (hc1 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hc2).elim)]
        change s((⟨1, _⟩ : Fin (t + 3)), ⟨2, _⟩) = s(u, v)
        rcases le_total u.1 v.1 with huv | hvu
        · have hmn := min_eq_left huv; have hmx := max_eq_right huv
          rw [show u = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega),
            show v = ⟨2, by omega⟩ from Fin.ext (by dsimp only; omega)]
        · have hmn := min_eq_right hvu; have hmx := max_eq_left hvu
          rw [show v = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega),
            show u = ⟨2, by omega⟩ from Fin.ext (by dsimp only; omega), Sym2.eq_swap]
      · have hc1 : ¬ (min u.1 v.1 = 0 ∧ max u.1 v.1 = 2) := by omega
        have hc2 : ¬ (min u.1 v.1 = 1 ∧ max u.1 v.1 = 2) := by omega
        have hc3 : (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) := ⟨h1, h2⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ (hc1 h).elim),
          ite_eq_right_iff.mpr (fun h ↦ (hc2 h).elim),
          ite_eq_left_iff.mpr (fun h ↦ (h hc3).elim)]
        change s((⟨0, _⟩ : Fin (t + 3)), ⟨1, _⟩) = s(u, v)
        rcases le_total u.1 v.1 with huv | hvu
        · have hmn := min_eq_left huv; have hmx := max_eq_right huv
          rw [show u = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega),
            show v = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega)]
        · have hmn := min_eq_right hvu; have hmx := max_eq_left hvu
          rw [show v = ⟨0, by omega⟩ from Fin.ext (by dsimp only; omega),
            show u = ⟨1, by omega⟩ from Fin.ext (by dsimp only; omega), Sym2.eq_swap]
    · have hmin : 2 ≤ min u.1 v.1 := le_min hu hv
      have hclamp : min (min u.1 v.1 + 1) (t + 2) = (min u.1 v.1 - 2) + 3 := by omega
      have hc1 : ¬ (min u.1 v.1 = 0 ∧ max u.1 v.1 = 2) := by omega
      have hc2 : ¬ (min u.1 v.1 = 1 ∧ max u.1 v.1 = 2) := by omega
      have hc3 : ¬ (min u.1 v.1 = 0 ∧ max u.1 v.1 = 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hc1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hc2 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hc3 h).elim)]
      simp_rw [hclamp]
      change s((⟨min u.1 v.1 - 2 + 2, _⟩ : Fin (t + 3)), ⟨min u.1 v.1 - 2 + 3, _⟩) = s(u, v)
      rcases hadj with hinc | hdec
      · have hmu : min u.1 v.1 = u.1 := Nat.min_eq_left (by omega)
        rw [show (⟨min u.1 v.1 - 2 + 2, _⟩ : Fin (t + 3)) = u from Fin.ext (by simp; omega),
          show (⟨min u.1 v.1 - 2 + 3, _⟩ : Fin (t + 3)) = v from Fin.ext (by simp; omega)]
      · have hmv : min u.1 v.1 = v.1 := Nat.min_eq_right (by omega)
        rw [show (⟨min u.1 v.1 - 2 + 2, _⟩ : Fin (t + 3)) = v from Fin.ext (by simp; omega),
          show (⟨min u.1 v.1 - 2 + 3, _⟩ : Fin (t + 3)) = u from Fin.ext (by simp; omega),
          Sym2.eq_swap]
  right_inv i := by
    match i with
    | ⟨0, _⟩ => simp
    | ⟨1, _⟩ => simp
    | ⟨2, _⟩ => simp
    | ⟨k + 3, hk⟩ =>
      have h1 : min (k + 2) (k + 3) = k + 2 := Nat.min_eq_left (by omega)
      have h2 : max (k + 2) (k + 3) = k + 3 := Nat.max_eq_right (by omega)
      have h3 : min (k + 2 + 1) (t + 2) = k + 3 := Nat.min_eq_left (by omega)
      apply Fin.ext
      simp only [Sym2.lift_mk, h1, h2]
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega),
        ite_eq_right_iff.mpr (fun h ↦ by omega)]
      exact h3

/-- Canonical edge index `0` of `k3TailGraph t` corresponds to `s(0, 2)`. -/
theorem k3TailEdgeIdx_zero (t : ℕ) (h : (k3TailGraph t).Adj ⟨0, by omega⟩ ⟨2, by omega⟩) :
    k3TailEdgeIdx t ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), h⟩ = ⟨0, by omega⟩ := by
  exact (k3TailEdgeIdx t).apply_symm_apply ⟨0, by omega⟩

/-- Canonical edge index `1` of `k3TailGraph t` corresponds to `s(1, 2)`. -/
theorem k3TailEdgeIdx_one (t : ℕ) (h : (k3TailGraph t).Adj ⟨1, by omega⟩ ⟨2, by omega⟩) :
    k3TailEdgeIdx t ⟨s(⟨1, by omega⟩, ⟨2, by omega⟩), h⟩ = ⟨1, by omega⟩ := by
  exact (k3TailEdgeIdx t).apply_symm_apply ⟨1, by omega⟩

/-- Canonical edge index `2` of `k3TailGraph t` corresponds to `s(0, 1)`. -/
theorem k3TailEdgeIdx_two (t : ℕ) (h : (k3TailGraph t).Adj ⟨0, by omega⟩ ⟨1, by omega⟩) :
    k3TailEdgeIdx t ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), h⟩ = ⟨2, by omega⟩ := by
  exact (k3TailEdgeIdx t).apply_symm_apply ⟨2, by omega⟩

/-- Canonical tail edge index `a + 1` of `k3TailGraph t` corresponds to `s(a, a + 1)`. -/
theorem k3TailEdgeIdx_tail (t : ℕ) {a : ℕ} (ha : 2 ≤ a) (ha1 : a + 1 < t + 3)
    (h : (k3TailGraph t).Adj ⟨a, by omega⟩ ⟨a + 1, ha1⟩) :
    k3TailEdgeIdx t ⟨s(⟨a, by omega⟩, ⟨a + 1, ha1⟩), h⟩ = ⟨a + 1, ha1⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  exact (k3TailEdgeIdx t).eq_symm_apply.mp (Subtype.ext rfl)

/-- Symmetric pair formula for the Section 4 easy `K_m` edge weights modulo `p`: for `q < r`,
coordinate `q` is `3^(r - q - 1)`, coordinate `r` is `1`, and all others are `0`. -/
def easyKmPairWeight (m p : ℕ) (q r t : Fin m) : ZMod p :=
  if q = r then 0
  else if t = min q r then (3 : ZMod p) ^ ((max q r).1 - (min q r).1 - 1)
  else if t = max q r then 1
  else 0

/-- Symmetry of `easyKmPairWeight` in its endpoint vertices `q` and `r`. -/
theorem easyKmPairWeight_symm (m p : ℕ) (q r t : Fin m) :
    easyKmPairWeight m p q r t = easyKmPairWeight m p r q t := by
  simp only [easyKmPairWeight, eq_comm (a := q), min_comm q r, max_comm q r]

/-- Easy `K_m` edge weight function `W' : (completeGraph (Fin m)).edgeSet → (Fin m → ZMod p)` from
Section 4 of Bolotnikov–Irmatov. -/
def easyKmWeights (m p : ℕ) : (completeGraph (Fin m)).edgeSet → (Fin m → ZMod p) :=
  fun e t ↦ Sym2.lift ⟨fun q r ↦ easyKmPairWeight m p q r t,
    fun q r ↦ easyKmPairWeight_symm m p q r t⟩ e.1

@[simp, grind =] theorem easyKmWeights_mk (m p : ℕ) {q r : Fin m} (h : q ≠ r) (t : Fin m) :
    easyKmWeights m p ⟨s(q, r), h⟩ t = easyKmPairWeight m p q r t := by
  rfl

/-- Evaluation of `easyKmWeights m p` on an ordered pair `q < r`. -/
theorem easyKmWeights_of_lt (m p : ℕ) {q r : Fin m} (hqr : q < r) (t : Fin m) :
    easyKmWeights m p ⟨s(q, r), hqr.ne⟩ t =
      if t = q then (3 : ZMod p) ^ (r.1 - q.1 - 1) else if t = r then 1 else 0 := by
  simp [easyKmWeights_mk, easyKmPairWeight, hqr.ne, min_eq_left hqr.le, max_eq_right hqr.le]

/-- Single step of the polynomial-time greedy peeling algorithm at vertex `i : Fin m`:
decodes `B i` modulo `p` into `0`, `1`, or `2` higher-index neighbors `{j > i}` and subtracts the
corresponding signed edge weights from `B`. -/
noncomputable def peelingStep (m p : ℕ) (i : Fin m) (B : Fin m → ZMod p) :
    Option (Finset (completeGraph (Fin m)).edgeSet × (Fin m → ZMod p)) :=
  let _ : DecidableEq (Finset (completeGraph (Fin m)).edgeSet) := Classical.decEq _
  if B i = 0 then some (∅, B)
  else
    let pos := (List.finRange m).findSome? fun j ↦
      if h : i < j then
        if (3 : ZMod p) ^ (j.1 - i.1 - 1) = B i then
          let e : (completeGraph (Fin m)).edgeSet := ⟨s(i, j), h.ne⟩
          some ({e}, fun t ↦ B t - easyKmWeights m p e t)
        else none
      else none
    let neg := (List.finRange m).findSome? fun j ↦
      if h : i < j then
        if -((3 : ZMod p) ^ (j.1 - i.1 - 1)) = B i then
          let e : (completeGraph (Fin m)).edgeSet := ⟨s(i, j), h.ne⟩
          some ({e}, fun t ↦ B t + easyKmWeights m p e t)
        else none
      else none
    let two := (List.finRange m).findSome? fun j₁ ↦
      (List.finRange m).findSome? fun j₂ ↦
        if h₁ : i < j₁ then
          if h₂ : i < j₂ then
            if j₁ ≠ j₂ then
              if (3 : ZMod p) ^ (j₁.1 - i.1 - 1) - (3 : ZMod p) ^ (j₂.1 - i.1 - 1) = B i then
                let e₁ : (completeGraph (Fin m)).edgeSet := ⟨s(i, j₁), h₁.ne⟩
                let e₂ : (completeGraph (Fin m)).edgeSet := ⟨s(i, j₂), h₂.ne⟩
                some ({e₁, e₂}, fun t ↦ B t - easyKmWeights m p e₁ t + easyKmWeights m p e₂ t)
              else none
            else none
          else none
        else none
    pos.or (neg.or two)

lemma peelingStep_def (m p : ℕ) (i : Fin m) (B : Fin m → ZMod p) :
    peelingStep m p i B =
      let _ : DecidableEq (Finset (completeGraph (Fin m)).edgeSet) := Classical.decEq _
      if B i = 0 then some (∅, B)
      else
        let pos := (List.finRange m).findSome? fun j ↦
          if h : i < j then
            if (3 : ZMod p) ^ (j.1 - i.1 - 1) = B i then
              let e : (completeGraph (Fin m)).edgeSet := ⟨s(i, j), h.ne⟩
              some ({e}, fun t ↦ B t - easyKmWeights m p e t)
            else none
          else none
        let neg := (List.finRange m).findSome? fun j ↦
          if h : i < j then
            if -((3 : ZMod p) ^ (j.1 - i.1 - 1)) = B i then
              let e : (completeGraph (Fin m)).edgeSet := ⟨s(i, j), h.ne⟩
              some ({e}, fun t ↦ B t + easyKmWeights m p e t)
            else none
          else none
        let two := (List.finRange m).findSome? fun j₁ ↦
          (List.finRange m).findSome? fun j₂ ↦
            if h₁ : i < j₁ then
              if h₂ : i < j₂ then
                if j₁ ≠ j₂ then
                  if (3 : ZMod p) ^ (j₁.1 - i.1 - 1) - (3 : ZMod p) ^ (j₂.1 - i.1 - 1) =
                      B i then
                    let e₁ : (completeGraph (Fin m)).edgeSet := ⟨s(i, j₁), h₁.ne⟩
                    let e₂ : (completeGraph (Fin m)).edgeSet := ⟨s(i, j₂), h₂.ne⟩
                    some ({e₁, e₂},
                      fun t ↦ B t - easyKmWeights m p e₁ t + easyKmWeights m p e₂ t)
                  else none
                else none
              else none
            else none
        pos.or (neg.or two) := by
  rfl

/-- Runs `peelingStep` across vertices `0, ..., m - 2` starting from `(∅, A)` and verifies that the
residual vector vanishes identically. -/
noncomputable def peelingLoop (m p : ℕ) (A : Fin m → ZMod p) :
    Option (Finset (completeGraph (Fin m)).edgeSet) :=
  let _ : DecidableEq (completeGraph (Fin m)).edgeSet := Classical.decEq _
  let state := (List.finRange m).dropLast.foldl
    (fun acc i ↦ acc.bind fun (edges, B) ↦
      (peelingStep m p i B).map fun (stepEdges, B') ↦ (edges ∪ stepEdges, B'))
    (some (∅, A))
  state.bind fun (edges, B) ↦ if (List.finRange m).all (fun t ↦ decide (B t = 0)) then
    some edges else none

lemma peelingLoop_def (m p : ℕ) (A : Fin m → ZMod p) :
    peelingLoop m p A =
      let _ : DecidableEq (completeGraph (Fin m)).edgeSet := Classical.decEq _
      let state := (List.finRange m).dropLast.foldl
        (fun acc i ↦ acc.bind fun (edges, B) ↦
          (peelingStep m p i B).map fun (stepEdges, B') ↦ (edges ∪ stepEdges, B'))
        (some (∅, A))
      state.bind fun (edges, B) ↦ if (List.finRange m).all (fun t ↦ decide (B t = 0)) then
        some edges else none := by
  rfl

/-- Public-key cryptosystem of Bolotnikov and Irmatov (`§4`): public parameters `(G, p, k, W)`
and private invertible `ZMod p`-linear operator `M : (Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p)`
mapping `W` to `W' = M ∘ W`. -/
structure BolotnikovIrmatovCryptosystem (V : Type*) [Fintype V] (G : SimpleGraph V)
    (p k : ℕ) where
  /-- Public edge weight function `W : G.edgeSet → (Fin k → ZMod p)`. -/
  pubWeight : G.edgeSet → (Fin k → ZMod p)
  /-- Private invertible `ZMod p`-linear operator `M` transforming `W` to `M ∘ W`. -/
  privLinear : (Fin k → ZMod p) ≃ₗ[ZMod p] (Fin k → ZMod p)

namespace BolotnikovIrmatovCryptosystem

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {p k : ℕ}

/-- Transformed private weight function `W' = M ∘ W` of a `BolotnikovIrmatovCryptosystem`. -/
def privWeight (sys : BolotnikovIrmatovCryptosystem V G p k) :
    G.edgeSet → (Fin k → ZMod p) :=
  fun e ↦ sys.privLinear (sys.pubWeight e)

@[simp, grind =] theorem privWeight_apply (sys : BolotnikovIrmatovCryptosystem V G p k)
    (e : G.edgeSet) : sys.privWeight e = sys.privLinear (sys.pubWeight e) := by
  rfl

/-- Public encryption map sending a matching sequence `es` to `altEdgeSum W es`. -/
def encrypt (sys : BolotnikovIrmatovCryptosystem V G p k) (es : List G.edgeSet) :
    Fin k → ZMod p :=
  altEdgeSum sys.pubWeight es

@[simp, grind =] theorem encrypt_def (sys : BolotnikovIrmatovCryptosystem V G p k)
    (es : List G.edgeSet) : sys.encrypt es = altEdgeSum sys.pubWeight es := by
  rfl

/-- Applying the private linear operator `M` to any ciphertext `sys.encrypt es` yields
`altEdgeSum sys.privWeight es`. -/
theorem privLinear_encrypt (sys : BolotnikovIrmatovCryptosystem V G p k) (es : List G.edgeSet) :
    sys.privLinear (sys.encrypt es) = altEdgeSum sys.privWeight es :=
  map_altEdgeSum sys.privLinear.toAddMonoidHom sys.pubWeight es

/-- Properness of public weights `sys.pubWeight` is equivalent to properness of transformed
weights `sys.privWeight`. -/
theorem isProperWeightFn_pub_iff_priv (sys : BolotnikovIrmatovCryptosystem V G p k) :
    G.IsProperWeightFn sys.pubWeight ↔ G.IsProperWeightFn sys.privWeight :=
  (IsProperWeightFn.comp_addEquiv sys.privLinear.toAddEquiv).symm

end BolotnikovIrmatovCryptosystem

end Papers.arxiv_2411_19351
