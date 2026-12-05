module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs
public import Mathlib.ModelTheory.Graph
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.arxiv_2408_13840.SymmetryTools
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.PSpace
import Mathlib.ModelTheory.Fraisse
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# The Random Graph: Core Semantics, `lem:random-graph-exists`, and `lem:random-graph-forall`

Formalizes the structural core of Section 5.3 (`main.tex:435-482`) on the canonical countable
Rado graph `TauCeti.radoGraph : SimpleGraph ℕ`:

* `graphVocab`, `isUltrahomogeneous_radoGraph_struct`, `isFinitelyBounded_radoGraph`,
  `IsFOReductOfRandomGraph`, `IsFOExpansionOfRandomGraph`, automorphism extension
  `exists_radoGraph_iso_map_tuple`, duality preservation, and `PSPACE` membership.
* Guarded strategies `RealizeAllTarget` (`∀^N` for `false`, `∀^E` for `true`), `AllNOptimal`,
  `AllEOptimal`, `RealizeExistsE` (`∃^E`), `ExistsEOptimal`, and the duality bridge
  `allEOptimal_dual_of_existsEOptimal`.
* **Lemma `lem:random-graph-exists`** (`breaksAnd_of_not_existsEOptimal`, `main.tex:445-459`).
* **Lemma `lem:random-graph-forall`** (`breaksOr_of_not_allNOptimal`, `main.tex:462-479`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity

/-! ### Random graph setup, ultrahomogeneity, and finite boundedness -/

section RandomGraphSetup

/-- Finite vocabulary for `Language.graph` (single binary adjacency symbol `E`). -/
@[expose] def graphVocab : Vocabulary Language.graph where
  count := 1
  symbol :=
    { toFun := fun _ => ⟨2, .adj⟩
      invFun := fun _ => 0
      left_inv := fun i => Subsingleton.elim _ _
      right_inv := by rintro ⟨_, ⟨⟩⟩; rfl }

/-- `TauCeti.radoGraph` is `Language.graph`-ultrahomogeneous (via
`SimpleGraph.HasExtensionProperty.isExtensionPair`). -/
theorem isUltrahomogeneous_radoGraph_struct :
    @Language.IsUltrahomogeneous Language.graph ℕ TauCeti.radoGraph.structure := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  rw [Language.isUltrahomogeneous_iff_IsExtensionPair Structure.cg_of_countable]
  exact @SimpleGraph.HasExtensionProperty.isExtensionPair ℕ ℕ
    TauCeti.radoGraph TauCeti.radoGraph TauCeti.hasExtensionProperty_radoGraph

/-- Every finite simple graph on `Fin k` embeds into `TauCeti.radoGraph`. -/
theorem exists_radoGraph_embedding_fin {k : ℕ} (H : SimpleGraph (Fin k)) :
    ∃ f : Fin k → ℕ, Function.Injective f ∧
      ∀ i j : Fin k, TauCeti.radoGraph.Adj (f i) (f j) ↔ H.Adj i j := by
  classical
  have hembFin : ∀ (m : ℕ) (hm : m ≤ k),
      ∃ f : Fin m → ℕ, Function.Injective f ∧
        ∀ i j : Fin m, TauCeti.radoGraph.Adj (f i) (f j) ↔
          H.Adj ⟨i.1, lt_of_lt_of_le i.2 hm⟩ ⟨j.1, lt_of_lt_of_le j.2 hm⟩ := by
    intro m
    induction m with
    | zero => intro _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      intro hm
      obtain ⟨f, hfinj, hfadj⟩ := ih (Nat.le_of_succ_le hm)
      let S : Finset ℕ := (Finset.univ.filter fun i : Fin m =>
        H.Adj ⟨m, hm⟩ ⟨i.1, by omega⟩).image f
      let U : Finset ℕ := (Finset.univ.filter fun i : Fin m =>
        ¬ H.Adj ⟨m, hm⟩ ⟨i.1, by omega⟩).image f
      have hdisj : Disjoint S U := by
        rw [Finset.disjoint_left]
        intro x hxS hxU
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hxS
        obtain ⟨j, hj, hij⟩ := Finset.mem_image.mp hxU
        have : i = j := hfinj hij.symm
        subst this
        exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hi).2
      obtain ⟨z, hz_notU, hzS, hzU⟩ :=
        SimpleGraph.hasExtensionProperty_def.mp TauCeti.hasExtensionProperty_radoGraph S U hdisj
      let f' : Fin (m + 1) → ℕ := fun i =>
        if h : i.1 < m then f ⟨i.1, h⟩ else z
      have hz_ne : ∀ i : Fin m, z ≠ f i := by
        intro i heq
        by_cases hadj : H.Adj ⟨m, hm⟩ ⟨i.1, by omega⟩
        · have hmem : f i ∈ S := Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          have := hzS (f i) hmem
          rw [heq] at this
          exact TauCeti.radoGraph.loopless.irrefl _ this
        · have hmem : f i ∈ U := Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          rw [← heq] at hmem
          exact hz_notU hmem
      refine ⟨f', fun i j hij => ?_, fun i j => ?_⟩
      · by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [f', hi, hj, ↓reduceDIte] at hij
          exact Fin.ext (congrArg (Fin.val (n := m)) (hfinj hij))
        · simp only [f', hi, hj, ↓reduceDIte] at hij
          exact absurd hij.symm (hz_ne ⟨i.1, hi⟩)
        · simp only [f', hi, hj, ↓reduceDIte] at hij
          exact absurd hij (hz_ne ⟨j.1, hj⟩)
        · exact Fin.ext (by omega)
      · by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [f', hi, hj, ↓reduceDIte]
          exact hfadj ⟨i.1, hi⟩ ⟨j.1, hj⟩
        · simp only [f', hi, hj, ↓reduceDIte]
          have hjm : j.1 = m := by omega
          have hjeq : (⟨j.1, lt_of_lt_of_le j.2 hm⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext hjm
          rw [hjeq, TauCeti.radoGraph.adj_comm, H.adj_comm]
          constructor
          · intro h
            by_contra hnot
            exact hzU (f ⟨i.1, hi⟩) (Finset.mem_image.mpr
              ⟨⟨i.1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩) h
          · intro h
            exact hzS (f ⟨i.1, hi⟩) (Finset.mem_image.mpr
              ⟨⟨i.1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
        · simp only [f', hi, hj, ↓reduceDIte]
          have him : i.1 = m := by omega
          have hieq : (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin k) = ⟨m, hm⟩ := Fin.ext him
          rw [hieq]
          constructor
          · intro h
            by_contra hnot
            exact hzU (f ⟨j.1, hj⟩) (Finset.mem_image.mpr
              ⟨⟨j.1, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩, rfl⟩) h
          · intro h
            exact hzS (f ⟨j.1, hj⟩) (Finset.mem_image.mpr
              ⟨⟨j.1, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
        · simp only [f', hi, hj, ↓reduceDIte]
          have h1 : i = j := Fin.ext (by omega)
          subst h1
          exact iff_of_false (TauCeti.radoGraph.loopless.irrefl _) (H.loopless.irrefl _)
  exact hembFin k le_rfl

private def isSimpleGraphBool {d : ℕ} (R : Fin d → Fin d → Bool) : Prop :=
  (∀ x, R x x = false) ∧ (∀ x y, R x y = true → R y x = true)

@[instance_reducible]
private def graphStructOfBool {d : ℕ} (R : Fin d → Fin d → Bool) :
    Language.graph.Structure (Fin d) where
  RelMap | .adj => fun x => R (x 0) (x 1) = true

/-- The Rado graph `(ℕ; E)` is finitely bounded: its age is the class of finite simple graphs,
characterized by forbidding all non-simple-graph `Language.graph`-structures of size at most `2`
(a loop on `1` vertex or an asymmetric pair on `2` vertices). -/
theorem isFinitelyBounded_radoGraph :
    @IsFinitelyBounded Language.graph ℕ TauCeti.radoGraph.structure := by
  classical
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  let Bad := { p : Σ d : Fin 3, (Fin d.1 → Fin d.1 → Bool) // ¬ isSimpleGraphBool p.2 }
  let eBad : Bad ≃ Fin (Fintype.card Bad) := Fintype.equivFin Bad
  refine ⟨Fintype.card Bad, fun i => (eBad.symm i).1.1.1,
    fun i => graphStructOfBool (eBad.symm i).1.2, fun k T => ?_⟩
  constructor
  · rintro ⟨emb⟩ i
    let _ : Language.graph.Structure (Fin (eBad.symm i).1.1.1) :=
      graphStructOfBool (eBad.symm i).1.2
    let _ : Language.graph.Structure (Fin k) := T
    refine ⟨fun emb' => ?_⟩
    let comp := emb.comp emb'
    apply (eBad.symm i).2
    refine ⟨fun x => ?_, fun x y hxy => ?_⟩
    · rw [Bool.eq_false_iff]
      intro hloop
      have hadj : TauCeti.radoGraph.Adj (comp x) (comp x) :=
        (comp.map_rel' (r := Language.adj) (x := ![x, x])).mpr hloop
      exact TauCeti.radoGraph.loopless.irrefl (comp x) hadj
    · have hadj : TauCeti.radoGraph.Adj (comp x) (comp y) :=
        (comp.map_rel' (r := Language.adj) (x := ![x, y])).mpr hxy
      exact (comp.map_rel' (r := Language.adj) (x := ![y, x])).mp
        ((TauCeti.radoGraph.adj_comm _ _).mp hadj)
  · intro hforb
    have hind : ∀ (d : Fin 3) (f : Fin d.1 → Fin k), Function.Injective f →
        isSimpleGraphBool (fun a b => decide (T.RelMap .adj ![f a, f b])) := by
      intro d f hf
      by_contra hbad
      let p : Bad := ⟨⟨d, fun a b => decide (T.RelMap .adj ![f a, f b])⟩, hbad⟩
      let i : Fin (Fintype.card Bad) := eBad p
      have hi : eBad.symm i = p := eBad.symm_apply_apply p
      have hemp : IsEmpty (@FirstOrder.Language.Embedding Language.graph
          (Fin p.1.1.1) (Fin k) (graphStructOfBool p.1.2) T) := hi ▸ hforb i
      let _ : Language.graph.Structure (Fin d.1) := graphStructOfBool p.1.2
      let _ : Language.graph.Structure (Fin k) := T
      let emb : Fin d.1 ↪[Language.graph] Fin k :=
        { toFun := f
          inj' := hf
          map_fun' := fun fn _ => Empty.elim fn
          map_rel' := by
            rintro _ ⟨⟩ x
            have hx : f ∘ x = ![f (x 0), f (x 1)] := by funext i; fin_cases i <;> rfl
            rw [hx]
            change T.RelMap .adj ![f (x 0), f (x 1)] ↔
              decide (T.RelMap .adj ![f (x 0), f (x 1)]) = true
            exact decide_eq_true_iff.symm }
      exact hemp.elim emb
    have hirr : ∀ x : Fin k, ¬ T.RelMap .adj ![x, x] := fun x hx => by
      have h := (hind ⟨1, by decide⟩ (fun _ => x) (fun a b _ => Subsingleton.elim a b)).1
        ⟨0, by decide⟩
      have ht : decide (T.RelMap .adj ![x, x]) = true := decide_eq_true hx
      exact absurd (ht.symm.trans h) (by decide)
    have hsym : ∀ x y : Fin k, T.RelMap .adj ![x, y] → T.RelMap .adj ![y, x] := by
      intro x y hxy
      by_cases heq : x = y
      · subst heq; exact absurd hxy (hirr x)
      · have hinj : Function.Injective ![x, y] := by
          intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        have h := (hind ⟨2, by decide⟩ ![x, y] hinj).2 ⟨0, by decide⟩ ⟨1, by decide⟩
          (by simpa using decide_eq_true hxy)
        simpa using of_decide_eq_true h
    let H : SimpleGraph (Fin k) :=
      { Adj := fun x y => T.RelMap .adj ![x, y]
        symm := ⟨fun _ _ h => hsym _ _ h⟩
        loopless := ⟨fun _ h => hirr _ h⟩ }
    obtain ⟨g, hginj, hgadj⟩ := exists_radoGraph_embedding_fin H
    let _ : Language.graph.Structure (Fin k) := T
    refine ⟨{
      toFun := g
      inj' := hginj
      map_fun' := fun fn _ => Empty.elim fn
      map_rel' := by
        rintro _ ⟨⟩ x
        have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
        have hgx : g ∘ x = ![g (x 0), g (x 1)] := by funext i; fin_cases i <;> rfl
        rw [hgx]; conv_rhs => rw [hx]
        exact hgadj (x 0) (x 1) }⟩

/-- A first-order reduct of the Random Graph `(ℕ; E)` (`main.tex:437`). -/
abbrev IsFOReductOfRandomGraph (L : Language.{0, 0}) [L.Structure ℕ] : Prop :=
  @IsFOReduct Language.graph L ℕ TauCeti.radoGraph.structure _

/-- A first-order expansion of the Random Graph `(ℕ; E)` (`main.tex:443`). -/
abbrev IsFOExpansionOfRandomGraph (L : Language.{0, 0}) [L.Structure ℕ] : Prop :=
  @IsFOExpansion Language.graph L ℕ TauCeti.radoGraph.structure _

/-- Any two tuples in `TauCeti.radoGraph` with the same equality and adjacency pattern are mapped
to each other by an automorphism `TauCeti.radoGraph ≃g TauCeti.radoGraph`. -/
theorem exists_radoGraph_iso_map_tuple {n : ℕ} (a b : Fin n → ℕ)
    (heq : ∀ i j : Fin n, a i = a j ↔ b i = b j)
    (hadj : ∀ i j : Fin n, TauCeti.radoGraph.Adj (a i) (a j) ↔
      TauCeti.radoGraph.Adj (b i) (b j)) :
    ∃ σ : TauCeti.radoGraph ≃g TauCeti.radoGraph, ∀ i : Fin n, σ (a i) = b i := by
  classical
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  let S : Language.graph.Substructure ℕ :=
    { carrier := Set.range a
      fun_mem := fun f _ => Empty.elim f }
  have hSfg : S.FG := by
    rw [Substructure.fg_iff_structure_fg, Structure.fg_iff_finite]
    exact Set.finite_range a
  let emb : S ↪[Language.graph] ℕ :=
    { toFun := fun x => b (Classical.choose x.2)
      inj' := by
        rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
        have h1 := Classical.choose_spec hx₁
        have h2 := Classical.choose_spec hx₂
        exact Subtype.ext (h1.symm.trans (((heq _ _).mpr hfeq).trans h2))
      map_fun' := fun f _ => Empty.elim f
      map_rel' := by
        rintro _ ⟨⟩ x
        let i0 := Classical.choose (x 0).2
        let i1 := Classical.choose (x 1).2
        have h0 : a i0 = (x 0).1 := Classical.choose_spec (x 0).2
        have h1 : a i1 = (x 1).1 := Classical.choose_spec (x 1).2
        change TauCeti.radoGraph.Adj (b i0) (b i1) ↔ TauCeti.radoGraph.Adj (x 0).1 (x 1).1
        rw [← h0, ← h1, ← hadj] }
  obtain ⟨g, hg⟩ := isUltrahomogeneous_radoGraph_struct S hSfg emb
  let σ : TauCeti.radoGraph ≃g TauCeti.radoGraph :=
    { toEquiv := g.toEquiv
      map_rel_iff' := fun {x y} => by
        change TauCeti.radoGraph.Adj (g x) (g y) ↔ TauCeti.radoGraph.Adj x y
        exact g.map_rel' (r := Language.adj) (x := ![x, y]) }
  refine ⟨σ, fun i => ?_⟩
  have hmem : a i ∈ S := ⟨i, rfl⟩
  have hgi := congrArg (fun (e : S ↪[Language.graph] ℕ) => e ⟨a i, hmem⟩) hg
  have hch := Classical.choose_spec hmem
  exact hgi.symm.trans ((heq _ i).mp hch)

/-- Every automorphism of `TauCeti.radoGraph` preserves every relation of any FO reduct of
the Random Graph. -/
theorem isFOReductOfRandomGraph_aut_invariant {L : Language.{0, 0}} [L.Structure ℕ]
    (hRed : IsFOReductOfRandomGraph L) {k : ℕ} (r : L.Relations k)
    (σ : TauCeti.radoGraph ≃g TauCeti.radoGraph) (a : Fin k → ℕ) :
    Structure.RelMap r (σ ∘ a) ↔ Structure.RelMap r a := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  obtain ⟨φ, hφ⟩ := hRed r
  let e : ℕ ≃[Language.graph] ℕ :=
    { toEquiv := σ.toEquiv
      map_fun' := fun f _ => Empty.elim f
      map_rel' := by
        rintro _ ⟨⟩ x
        change TauCeti.radoGraph.Adj (σ (x 0)) (σ (x 1)) ↔ TauCeti.radoGraph.Adj (x 0) (x 1)
        exact σ.map_rel_iff }
  rw [hφ, hφ]
  exact StrongHomClass.realize_formula e φ

/-- Duality preserves FO reducts of the Random Graph. -/
theorem isFOReductOfRandomGraph_dual {L : Language.{0, 0}} [L.IsRelational] [S : L.Structure ℕ]
    (hRed : IsFOReductOfRandomGraph L) :
    @IsFOReductOfRandomGraph L (@dualStructure L _ ℕ S) := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  intro k r
  obtain ⟨φ, hφ⟩ := hRed r
  exact ⟨∼φ, fun x => by change ¬ Structure.RelMap r x ↔ _; rw [hφ]; simp⟩

/-- Every FO reduct of the Random Graph has model-checking in `PSPACE` (via `prop:in-Pspace`). -/
theorem mem_PSPACE_MC_of_isFOReductOfRandomGraph {L : Language.{0, 0}}
    (v : Vocabulary L) [L.Structure ℕ] (hRed : IsFOReductOfRandomGraph L) :
    MC L ℕ ∈ PSPACE (encPEFSentence v) := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  exact mem_PSPACE_MC_of_isFOReduct_finitelyBounded_homogeneous graphVocab v
    hRed isFinitelyBounded_radoGraph isUltrahomogeneous_radoGraph_struct

end RandomGraphSetup

/-! ### All-`N`, all-`E`, and exists-`E` strategies (`main.tex:439-442`) -/

section RandomGraphStrategies

/-- Universal guarded strategy (`∀^N` when `bTarget = false`, `∀^E` when `bTarget = true`,
`main.tex:440-441`): every universal variable is evaluated to a vertex distinct from all
previously played elements `played` with uniform adjacency `bTarget` to `played`. -/
@[expose] def RealizeAllTarget {L : Language.{0, 0}} (bTarget : Bool) :
    List (QKind × ℕ) → Finset ℕ → PEFFormula L → (ℕ → ℕ) → [L.Structure ℕ] → Prop
  | [], _, φ, ρ, _ => φ.Realize ℕ ρ
  | (.all, x) :: qs, played, φ, ρ, _ =>
      ∀ a : ℕ, (∀ v ∈ played, a ≠ v ∧ (TauCeti.radoGraph.Adj a v ↔ bTarget = true)) →
        RealizeAllTarget bTarget qs (insert a played) φ (Function.update ρ x a)
  | (.ex, x) :: qs, played, φ, ρ, _ =>
      ∃ a : ℕ, RealizeAllTarget bTarget qs (insert a played) φ (Function.update ρ x a)

@[simp] theorem realizeAllTarget_nil {L : Language.{0, 0}} [L.Structure ℕ] (bTarget : Bool)
    (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ) :
    RealizeAllTarget bTarget [] played φ ρ ↔ φ.Realize ℕ ρ := Iff.rfl
@[simp] theorem realizeAllTarget_cons_all {L : Language.{0, 0}} [L.Structure ℕ] (bTarget : Bool)
    (x : ℕ) (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ) :
    RealizeAllTarget bTarget ((.all, x) :: qs) played φ ρ ↔
      ∀ a : ℕ, (∀ v ∈ played, a ≠ v ∧ (TauCeti.radoGraph.Adj a v ↔ bTarget = true)) →
        RealizeAllTarget bTarget qs (insert a played) φ (Function.update ρ x a) := Iff.rfl
@[simp] theorem realizeAllTarget_cons_ex {L : Language.{0, 0}} [L.Structure ℕ] (bTarget : Bool)
    (x : ℕ) (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ) :
    RealizeAllTarget bTarget ((.ex, x) :: qs) played φ ρ ↔
      ∃ a : ℕ, RealizeAllTarget bTarget qs (insert a played) φ (Function.update ρ x a) := Iff.rfl

/-- Closed satisfaction under the `∀^N` (`bTarget = false`) or `∀^E` (`bTarget = true`) strategy. -/
@[expose] def ModelsAllTarget {L : Language.{0, 0}} [L.Structure ℕ] (bTarget : Bool)
    (qs : List (QKind × ℕ)) (φ : PEFFormula L) : Prop :=
  ∀ ρ : ℕ → ℕ, RealizeAllTarget bTarget qs ∅ φ ρ

/-- Optimality of the `∀^N` (`bTarget = false`) or `∀^E` (`bTarget = true`) strategy
for Universal. -/
@[expose] def AllTargetOptimal (L : Language.{0, 0}) [L.Structure ℕ] (bTarget : Bool) : Prop :=
  ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L),
    (applyPrefix qs φ).Closed → (ModelsAllTarget bTarget qs φ ↔ (applyPrefix qs φ).Models ℕ)

/-- The **all-`N`** strategy `∀^N` is optimal for Universal (`main.tex:441`). -/
abbrev AllNOptimal (L : Language.{0, 0}) [L.Structure ℕ] : Prop :=
  AllTargetOptimal L false

/-- The **all-`E`** strategy `∀^E` is optimal for Universal (`main.tex:441`). -/
abbrev AllEOptimal (L : Language.{0, 0}) [L.Structure ℕ] : Prop :=
  AllTargetOptimal L true

/-- Existential guarded strategy `∃^E` (`main.tex:441`): every existential variable is evaluated
to a vertex adjacent in `TauCeti.radoGraph` to all previously played elements `played`. -/
@[expose] def RealizeExistsE {L : Language.{0, 0}} :
    List (QKind × ℕ) → Finset ℕ → PEFFormula L → (ℕ → ℕ) → [L.Structure ℕ] → Prop
  | [], _, φ, ρ, _ => φ.Realize ℕ ρ
  | (.all, x) :: qs, played, φ, ρ, _ =>
      ∀ a : ℕ, RealizeExistsE qs (insert a played) φ (Function.update ρ x a)
  | (.ex, x) :: qs, played, φ, ρ, _ =>
      ∃ a : ℕ, (∀ v ∈ played, TauCeti.radoGraph.Adj a v) ∧
        RealizeExistsE qs (insert a played) φ (Function.update ρ x a)

@[simp] theorem realizeExistsE_nil {L : Language.{0, 0}} [L.Structure ℕ]
    (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ) :
    RealizeExistsE [] played φ ρ ↔ φ.Realize ℕ ρ := Iff.rfl
@[simp] theorem realizeExistsE_cons_all {L : Language.{0, 0}} [L.Structure ℕ]
    (x : ℕ) (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ) :
    RealizeExistsE ((.all, x) :: qs) played φ ρ ↔
      ∀ a : ℕ, RealizeExistsE qs (insert a played) φ (Function.update ρ x a) := Iff.rfl
@[simp] theorem realizeExistsE_cons_ex {L : Language.{0, 0}} [L.Structure ℕ]
    (x : ℕ) (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ) :
    RealizeExistsE ((.ex, x) :: qs) played φ ρ ↔
      ∃ a : ℕ, (∀ v ∈ played, TauCeti.radoGraph.Adj a v) ∧
        RealizeExistsE qs (insert a played) φ (Function.update ρ x a) := Iff.rfl

/-- Closed satisfaction under the `∃^E` strategy for Existential. -/
@[expose] def ModelsExistsE {L : Language.{0, 0}} [L.Structure ℕ]
    (qs : List (QKind × ℕ)) (φ : PEFFormula L) : Prop :=
  ∀ ρ : ℕ → ℕ, RealizeExistsE qs ∅ φ ρ

/-- Optimality of the **exists-`E`** strategy `∃^E` for Existential (`main.tex:441`). -/
@[expose] def ExistsEOptimal (L : Language.{0, 0}) [L.Structure ℕ] : Prop :=
  ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L),
    (applyPrefix qs φ).Closed → (ModelsExistsE qs φ ↔ (applyPrefix qs φ).Models ℕ)

theorem realizeAllTarget_of_realize {L : Language.{0, 0}} [L.Structure ℕ] (bTarget : Bool) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ),
      (applyPrefix qs φ).Realize ℕ ρ → RealizeAllTarget bTarget qs played φ ρ
  | [], _, _, _, h => h
  | (.all, x) :: qs, played, φ, ρ, h =>
      fun a _ => realizeAllTarget_of_realize bTarget qs (insert a played) φ
        (Function.update ρ x a) (h a)
  | (.ex, x) :: qs, played, φ, ρ, ⟨a, ha⟩ =>
      ⟨a, realizeAllTarget_of_realize bTarget qs (insert a played) φ (Function.update ρ x a) ha⟩

theorem realize_of_realizeExistsE {L : Language.{0, 0}} [L.Structure ℕ] :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ),
      RealizeExistsE qs played φ ρ → (applyPrefix qs φ).Realize ℕ ρ
  | [], _, _, _, h => h
  | (.all, x) :: qs, played, φ, ρ, h =>
      fun a => realize_of_realizeExistsE qs (insert a played) φ (Function.update ρ x a) (h a)
  | (.ex, x) :: qs, played, φ, ρ, ⟨a, _, ha⟩ =>
      ⟨a, realize_of_realizeExistsE qs (insert a played) φ (Function.update ρ x a) ha⟩

/-- Prefix duality swapping `∀` and `∃` on a quantifier prefix. -/
private def dualPrefix : List (QKind × ℕ) → List (QKind × ℕ)
  | [] => []
  | (.all, x) :: qs => (.ex, x) :: dualPrefix qs
  | (.ex, x) :: qs => (.all, x) :: dualPrefix qs

private theorem dualFormula_applyPrefix {L : Language.{0, 0}} :
    ∀ (qs : List (QKind × ℕ)) (φ : PEFFormula L),
      (applyPrefix qs φ).dual = applyPrefix (dualPrefix qs) φ.dual
  | [], _ => rfl
  | (.all, x) :: qs, φ => by simp [dualPrefix, PEFFormula.dual,
    dualFormula_applyPrefix]
  | (.ex, x) :: qs, φ => by simp [dualPrefix, PEFFormula.dual, dualFormula_applyPrefix]

private theorem dualPrefix_involutive : ∀ qs : List (QKind × ℕ), dualPrefix (dualPrefix qs) = qs
  | [] => rfl
  | (.all, _) :: qs => by simp [dualPrefix, dualPrefix_involutive qs]
  | (.ex, _) :: qs => by simp [dualPrefix, dualPrefix_involutive qs]

private theorem realizeAllE_dual_iff_not_realizeExistsE {L : Language.{0, 0}} [L.IsRelational]
    [S : L.Structure ℕ] :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ),
      @RealizeAllTarget L true (dualPrefix qs) played φ.dual ρ (@dualStructure L _ ℕ S) ↔
        ¬ @RealizeExistsE L qs played φ ρ S
  | [], _, φ, ρ => by
    simp only [dualPrefix, RealizeAllTarget, RealizeExistsE]
    exact realize_dual φ ρ
  | (.all, x) :: qs, played, φ, ρ => by
    simp only [dualPrefix, RealizeAllTarget, RealizeExistsE, not_forall]
    exact exists_congr fun a =>
      realizeAllE_dual_iff_not_realizeExistsE qs (insert a played) φ (Function.update ρ x a)
  | (.ex, x) :: qs, played, φ, ρ => by
    simp only [dualPrefix, RealizeAllTarget, RealizeExistsE, not_exists, not_and]
    refine forall_congr' fun a => ?_
    have hguard : (∀ v ∈ played, a ≠ v ∧ (TauCeti.radoGraph.Adj a v ↔ True)) ↔
        (∀ v ∈ played, TauCeti.radoGraph.Adj a v) :=
      forall₂_congr fun v _ =>
        ⟨fun h => h.2.mpr trivial, fun h => ⟨TauCeti.radoGraph.ne_of_adj h, iff_of_true h trivial⟩⟩
    exact imp_congr hguard
      (realizeAllE_dual_iff_not_realizeExistsE qs (insert a played) φ (Function.update ρ x a))

/-- Duality bridge: if `∃^E` is optimal for Existential on `B`, then `∀^E` is optimal for
Universal on `B.dual`. -/
theorem allEOptimal_dual_of_existsEOptimal {L : Language.{0, 0}} [L.IsRelational]
    [S : L.Structure ℕ] (hOpt : ExistsEOptimal L) :
    @AllEOptimal L (@dualStructure L _ ℕ S) := by
  intro qs φ hcl
  have hcl_d : (applyPrefix (dualPrefix qs) φ.dual).Closed := by
    rw [← dualFormula_applyPrefix]
    simpa [PEFFormula.closed_iff, PEFFormula.freeVars_dual] using hcl
  have hmod_iff : @ModelsAllTarget L (@dualStructure L _ ℕ S) true qs φ ↔
      ¬ ModelsExistsE (dualPrefix qs) φ.dual := by
    constructor
    · intro hAll hEx
      have h1 := hAll (fun _ => 0)
      rw [← dualPrefix_involutive qs, ← PEFFormula.dual_dual φ] at h1
      exact (realizeAllE_dual_iff_not_realizeExistsE (dualPrefix qs) ∅ φ.dual (fun _ => 0)).mp
        h1 (hEx (fun _ => 0))
    · intro hnotEx ρ
      rw [← dualPrefix_involutive qs, ← PEFFormula.dual_dual φ]
      rw [realizeAllE_dual_iff_not_realizeExistsE]
      intro hEx
      apply hnotEx
      intro ρ'
      have hsame : ∀ (qs' : List (QKind × ℕ)) (played : Finset ℕ) (ψ : PEFFormula L) (ρ₁ ρ₂ : ℕ →
        ℕ),
          (∀ z ∈ (applyPrefix qs' ψ).freeVars, ρ₁ z = ρ₂ z) →
          (RealizeExistsE qs' played ψ ρ₁ ↔ RealizeExistsE qs' played ψ ρ₂) := by
        intro qs'
        induction qs' with
        | nil => intro _ ψ ρ₁ ρ₂ h; exact ψ.realize_congr h
        | cons q qs' ih =>
          rcases q with ⟨qk, x⟩
          intro played ψ ρ₁ ρ₂ h
          cases qk
          · refine forall_congr' fun a => ih (insert a played) ψ _ _ fun z hz => ?_
            by_cases hzx : z = x
            · subst hzx; simp
            · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
              exact h z (by simp [hzx, hz])
          · refine exists_congr fun a => and_congr_right fun _ =>
              ih (insert a played) ψ _ _ fun z hz => ?_
            by_cases hzx : z = x
            · subst hzx; simp
            · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
              exact h z (by simp [hzx, hz])
      exact (hsame (dualPrefix qs) ∅ φ.dual ρ ρ' fun z hz => by
        rw [hcl_d] at hz; simp at hz).mp hEx
  rw [hmod_iff, hOpt (dualPrefix qs) φ.dual hcl_d]
  constructor
  · intro hnot ρ
    rw [← PEFFormula.dual_dual (applyPrefix qs φ), realize_dual, dualFormula_applyPrefix]
    intro hreal
    apply hnot
    intro ρ'
    exact ((applyPrefix (dualPrefix qs) φ.dual).realize_congr fun z hz => by
      rw [hcl_d] at hz; simp at hz).mp hreal
  · intro hmod hmod_d
    have h1 := hmod (fun _ => 0)
    rw [← PEFFormula.dual_dual (applyPrefix qs φ), realize_dual, dualFormula_applyPrefix] at h1
    exact h1 (hmod_d (fun _ => 0))

end RandomGraphStrategies

/-! ### Alpha-renaming helper and `lem:random-graph-exists` / `lem:random-graph-forall` -/

section RandomGraphBreaking

private def renamePrefixAux {L : Language.{0, 0}} (env : ℕ → ℕ) (next : ℕ) :
    List (QKind × ℕ) → PEFFormula L → List (QKind × ℕ) × PEFFormula L
  | [], φ => ([], φ.substFree env)
  | (qk, x) :: qs, φ =>
      let res := renamePrefixAux (Function.update env x next) (next + 1) qs φ
      ((qk, next) :: res.1, res.2)

private theorem renamePrefixAux_spec {L : Language.{0, 0}} [L.Structure ℕ] :
    ∀ (qs : List (QKind × ℕ)) (env : ℕ → ℕ) (next : ℕ) (φ : PEFFormula L),
      (∀ z ∈ (applyPrefix qs φ).freeVars, env z < next) →
      let res := renamePrefixAux env next qs φ
      res.1 = (qs.zipIdx next).map (fun p => (p.1.1, p.2)) ∧
      res.2.freeVars ⊆ (applyPrefix qs φ).freeVars.image env ∪
        ((Finset.range qs.length).image (· + next)) ∧
      (∀ (ρ₁ ρ₂ : ℕ → ℕ), (∀ z ∈ (applyPrefix qs φ).freeVars, ρ₂ (env z) = ρ₁ z) →
        ((applyPrefix res.1 res.2).Realize ℕ ρ₂ ↔ (applyPrefix qs φ).Realize ℕ ρ₁)) ∧
      (∀ (played : Finset ℕ) (ρ₁ ρ₂ : ℕ → ℕ),
        (∀ z ∈ (applyPrefix qs φ).freeVars, ρ₂ (env z) = ρ₁ z) →
        (RealizeExistsE res.1 played res.2 ρ₂ ↔ RealizeExistsE qs played φ ρ₁)) ∧
      (∀ (bTarget : Bool) (played : Finset ℕ) (ρ₁ ρ₂ : ℕ → ℕ),
        (∀ z ∈ (applyPrefix qs φ).freeVars, ρ₂ (env z) = ρ₁ z) →
        (RealizeAllTarget bTarget res.1 played res.2 ρ₂ ↔
          RealizeAllTarget bTarget qs played φ ρ₁))
  | [], env, next, φ, _ => by
    refine ⟨rfl, ?_, fun ρ₁ ρ₂ h => ?_, fun _ ρ₁ ρ₂ h => ?_, fun _ _ ρ₁ ρ₂ h => ?_⟩
    · simp only [renamePrefixAux, List.length_nil, Finset.range_zero, Finset.image_empty,
        Finset.union_empty, applyPrefix_nil]
      exact PEFFormula.freeVars_substFree_subset env φ
    · simp only [renamePrefixAux, applyPrefix_nil, PEFFormula.realize_substFree]
      exact φ.realize_congr h
    · simp only [renamePrefixAux, RealizeExistsE, PEFFormula.realize_substFree]
      exact φ.realize_congr h
    · simp only [renamePrefixAux, RealizeAllTarget, PEFFormula.realize_substFree]
      exact φ.realize_congr h
  | (qk, x) :: qs, env, next, φ, hlt => by
    have hlt' : ∀ z ∈ (applyPrefix qs φ).freeVars, Function.update env x next z < next + 1 := by
      intro z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        have := hlt z (by cases qk <;> simp [hzx, hz]); omega
    obtain ⟨h1, h2, h3, h4, h5⟩ :=
      renamePrefixAux_spec qs (Function.update env x next) (next + 1) φ hlt'
    have hagree : ∀ (ρ₁ ρ₂ : ℕ → ℕ) (a : ℕ),
        (∀ z ∈ (applyPrefix ((qk, x) :: qs) φ).freeVars, ρ₂ (env z) = ρ₁ z) →
        ∀ z ∈ (applyPrefix qs φ).freeVars,
          Function.update ρ₂ next a (Function.update env x next z) = Function.update ρ₁ x a z := by
      intro ρ₁ ρ₂ a h z hz
      by_cases hzx : z = x
      · subst hzx; simp
      · have hne : env z ≠ next := by
          have := hlt z (by cases qk <;> simp [hzx, hz]); omega
        rw [Function.update_of_ne hzx, Function.update_of_ne hne, Function.update_of_ne hzx]
        exact h z (by cases qk <;> simp [hzx, hz])
    refine ⟨?_, ?_, fun ρ₁ ρ₂ h => ?_, fun played ρ₁ ρ₂ h => ?_, fun b played ρ₁ ρ₂ h => ?_⟩
    · simp [renamePrefixAux, List.zipIdx_cons, h1]
    · intro z hz
      have hsub := h2 hz
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hsub ⊢
      rcases hsub with ⟨w, hw, rfl⟩ | ⟨k, hk, rfl⟩
      · by_cases hwx : w = x
        · subst hwx; simp only [Function.update_self]
          exact Or.inr ⟨0, by simp, by omega⟩
        · rw [Function.update_of_ne hwx]
          exact Or.inl ⟨w, by cases qk <;> simp [hwx, hw], rfl⟩
      · exact Or.inr ⟨k + 1, by simp; omega, by omega⟩
    · cases qk
      · simp only [renamePrefixAux, applyPrefix_cons_all, PEFFormula.realize_all]
        exact forall_congr' fun a => h3 _ _ (hagree ρ₁ ρ₂ a h)
      · simp only [renamePrefixAux, applyPrefix_cons_ex, PEFFormula.realize_ex]
        exact exists_congr fun a => h3 _ _ (hagree ρ₁ ρ₂ a h)
    · cases qk <;> simp only [renamePrefixAux, RealizeExistsE]
      · exact forall_congr' fun a => h4 (insert a played) _ _ (hagree ρ₁ ρ₂ a h)
      · exact exists_congr fun a => and_congr_right fun _ =>
          h4 (insert a played) _ _ (hagree ρ₁ ρ₂ a h)
    · cases qk <;> simp only [renamePrefixAux, RealizeAllTarget]
      · exact forall_congr' fun a => imp_congr_right fun _ =>
          h5 b (insert a played) _ _ (hagree ρ₁ ρ₂ a h)
      · exact exists_congr fun a => h5 b (insert a played) _ _ (hagree ρ₁ ρ₂ a h)

/-- **Lemma `lem:random-graph-exists`** (`main.tex:445-459`): on any first-order expansion `B` of
the Random Graph `(ℕ; E)`, if the `∃^E` strategy is not optimal for Existential, then `∧` breaks
on `B`. -/
theorem breaksAnd_of_not_existsEOptimal {L : Language.{0, 0}} [L.Structure ℕ]
    (hExp : IsFOExpansionOfRandomGraph L) (hNot : ¬ ExistsEOptimal L) :
    BreaksAnd L ℕ := by
  classical
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  obtain ⟨eRel, heRel⟩ := hExp.2 (Language.adj)
  have heAdj : ∀ x y : ℕ, Structure.RelMap eRel ![x, y] ↔ TauCeti.radoGraph.Adj x y := fun x y => by
    exact heRel ![x, y]
  unfold ExistsEOptimal at hNot
  push Not at hNot
  obtain ⟨qs₀, φ₀, hcl₀, hne⟩ := hNot
  have hmod₀ : (applyPrefix qs₀ φ₀).Models ℕ ∧ ¬ ModelsExistsE qs₀ φ₀ := by
    rcases hne with ⟨hEx, hnotM⟩ | ⟨hnotEx, hm⟩
    · exact absurd (fun ρ => realize_of_realizeExistsE qs₀ ∅ φ₀ ρ (hEx ρ)) hnotM
    · exact ⟨hm, hnotEx⟩
  -- Alpha-rename `qs₀` to distinct sequential variables `0, ..., m - 1`
  let res := renamePrefixAux id 0 qs₀ φ₀
  obtain ⟨hqsEq, hfvSub, hrealEq, hexEq, _⟩ :=
    renamePrefixAux_spec qs₀ id 0 φ₀ (fun z hz => by rw [hcl₀] at hz; simp at hz)
  let qs := res.1
  let φ := res.2
  have hqs_len : qs.length = qs₀.length := by simp [qs, res, hqsEq]
  have hfv_lt : ∀ z ∈ φ.freeVars, z < qs₀.length := fun z hz => by
    have := hfvSub hz
    rw [hcl₀] at this
    simp only [Finset.image_empty, Finset.empty_union, Finset.mem_image,
      Finset.mem_range, add_zero] at this
    obtain ⟨k, hk, rfl⟩ := this; exact hk
  have hmod : (applyPrefix qs φ).Models ℕ := fun ρ =>
    (hrealEq (fun _ => 0) ρ fun z hz => by rw [hcl₀] at hz; simp at hz).mpr (hmod₀.1 (fun _ => 0))
  have hnotEx : ¬ ModelsExistsE qs φ := fun hEx => hmod₀.2 fun ρ =>
    (hexEq ∅ ρ (fun _ => 0) fun z hz => by rw [hcl₀] at hz; simp at hz).mp (hEx (fun _ => 0))
  -- Collect all pairs `(u, i)` with `u < i < qs₀.length` and `qs[i] = (.ex, i)`
  let edgePairs : List (ℕ × ℕ) :=
    (List.range qs₀.length).flatMap fun i =>
      if (qs.getD i (.all, 0)).1 = .ex then (List.range i).map (·, i) else []
  have hedge_ne : edgePairs ≠ [] := by
    intro hemp
    -- If there are no existential variables after any earlier variable, `RealizeExistsE = Realize`!
    apply hnotEx
    intro ρ
    have htriv : ∀ (t : ℕ) (ht : t ≤ qs₀.length) (played : Finset ℕ) (ρ' : ℕ → ℕ),
        (t = 0 → played = ∅) →
        (applyPrefix (qs.drop t) φ).Realize ℕ ρ' →
        RealizeExistsE (qs.drop t) played φ ρ' := by
      intro t
      have haux : ∀ (rem t : ℕ), t + rem = qs₀.length →
          ∀ (played : Finset ℕ) (ρ' : ℕ → ℕ),
            (t = 0 → played = ∅) →
            (applyPrefix (qs.drop t) φ).Realize ℕ ρ' →
            RealizeExistsE (qs.drop t) played φ ρ' := by
        intro rem
        induction rem with
        | zero =>
          intro t ht played ρ' _ h
          have hdrop : qs.drop t = [] := by rw [List.drop_eq_nil_iff]; omega
          simpa [hdrop, RealizeExistsE] using h
        | succ rem ih =>
          intro t ht played ρ' hp0 h
          have htlt : t < qs.length := by omega
          have htm : t < qs₀.length := by omega
          have hdrop : qs.drop t = qs[t]'htlt :: qs.drop (t + 1) := List.drop_eq_getElem_cons htlt
          have hqst : qs[t]'htlt = ((qs₀[t]'htm).1, t) := by
            simp [qs, res, hqsEq, List.getElem_zipIdx]
          rw [hdrop, hqst] at h ⊢
          cases hqk : (qs₀[t]'htm).1
          · rw [hqk] at h
            simp only [applyPrefix_cons_all, PEFFormula.realize_all, RealizeExistsE] at h ⊢
            intro a
            exact ih (t + 1) (by omega) (insert a played) (Function.update ρ' t a)
              (fun h0 => by omega) (h a)
          · rw [hqk] at h
            simp only [applyPrefix_cons_ex, PEFFormula.realize_ex, RealizeExistsE] at h ⊢
            obtain ⟨a, ha⟩ := h
            have ht0 : t = 0 := by
              by_contra hne0
              have hgt0 : 0 < t := Nat.pos_of_ne_zero hne0
              have hgd : (qs.getD t (.all, 0)).1 = .ex := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlt, Option.getD_some,
                  hqst, hqk]
              have hmem : (0, t) ∈ edgePairs := by
                rw [List.mem_flatMap]
                exact ⟨t, List.mem_range.mpr htm, (by
                  simp only [hgd, ↓reduceIte, List.mem_map, List.mem_range]
                  exact ⟨0, hgt0, rfl⟩)⟩
              rw [hemp] at hmem; simp at hmem
            refine ⟨a, fun v hv => by rw [hp0 ht0] at hv; simp at hv,
              ih (t + 1) (by omega) (insert a played) (Function.update ρ' t a)
                (fun h0 => by omega) ha⟩
      intro ht; exact haux (qs₀.length - t) t (by omega)
    exact htriv 0 (Nat.zero_le _) ∅ ρ (fun _ => rfl) (by simpa using hmod ρ)
  let edgeAtom (p : ℕ × ℕ) : PEFFormula L := .rel eRel ![p.1, p.2]
  have hedgeAtom : ∀ (p : ℕ × ℕ) (ρ : ℕ → ℕ),
      (edgeAtom p).Realize ℕ ρ ↔ TauCeti.radoGraph.Adj (ρ p.1) (ρ p.2) := fun p ρ => by
    rw [← heAdj (ρ p.1) (ρ p.2)]
    exact iff_of_eq (congrArg (Structure.RelMap eRel) (by funext i; fin_cases i <;> rfl))
  obtain ⟨p₀, ps₀, hEP₀⟩ := List.exists_cons_of_ne_nil hedge_ne
  let bigAndE : PEFFormula L := pefBigAnd (edgeAtom p₀) (ps₀.map edgeAtom)
  have hbigAndE_real : ∀ ρ : ℕ → ℕ,
      bigAndE.Realize ℕ ρ ↔ ∀ p ∈ edgePairs, TauCeti.radoGraph.Adj (ρ p.1) (ρ p.2) := by
    intro ρ
    rw [hEP₀]
    simp only [bigAndE, realize_pefBigAnd, List.mem_cons, forall_eq_or_imp, List.mem_map]
    refine and_congr (hedgeAtom p₀ ρ) ?_
    constructor
    · intro h q hq; exact (hedgeAtom q ρ).mp (h (edgeAtom q) ⟨q, hq, rfl⟩)
    · rintro h _ ⟨q, hq, rfl⟩; exact (hedgeAtom q ρ).mpr (h q hq)
  have hbigAndE_fv : ∀ z ∈ bigAndE.freeVars, z < qs₀.length := by
    intro z hz
    simp only [bigAndE, mem_freeVars_pefBigAnd, List.mem_map] at hz
    have hp_lt : ∀ q ∈ edgePairs, q.1 < qs₀.length ∧ q.2 < qs₀.length := fun q hq => by
      rw [List.mem_flatMap] at hq
      obtain ⟨i, hi, hq'⟩ := hq
      have hi' := List.mem_range.mp hi
      split_ifs at hq'
      · rw [List.mem_map] at hq'
        obtain ⟨u, hu, rfl⟩ := hq'
        have hu' := List.mem_range.mp hu
        exact ⟨lt_trans hu' hi', hi'⟩
      · simp at hq'
    rcases hz with h0 | ⟨_, ⟨q, hq, rfl⟩, hz0⟩
    · have hlt := hp_lt p₀ (hEP₀ ▸ List.mem_cons_self)
      simp only [edgeAtom, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
        true_and] at h0
      obtain ⟨j, rfl⟩ := h0; fin_cases j <;> simp [hlt.1, hlt.2]
    · have hlt := hp_lt q (hEP₀ ▸ List.mem_cons_of_mem _ hq)
      simp only [edgeAtom, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
        true_and] at hz0
      obtain ⟨j, rfl⟩ := hz0; fin_cases j <;> simp [hlt.1, hlt.2]
  have hclAnd : (applyPrefix qs (φ.and bigAndE)).Closed := by
    rw [closed_applyPrefix_iff']
    intro z hz
    have hlt : z < qs₀.length := by
      simp only [PEFFormula.freeVars_and, Finset.mem_union] at hz
      rcases hz with h1 | h2
      · exact hfv_lt z h1
      · exact hbigAndE_fv z h2
    have hmem : ((qs₀[z]'hlt).1, z) ∈ qs := by
      simp only [qs, res, hqsEq, List.mem_map]
      refine ⟨(qs₀[z]'hlt, z), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨z, by simp [hlt], by simp [List.getElem_zipIdx]⟩
    exact ⟨((qs₀[z]'hlt).1, z), hmem, rfl⟩
  -- 1. `applyPrefix qs (φ ∧ bigAndE)` is FALSE (any play gives a `RealizeExistsE` play!)
  have hfalseAnd : ¬ (applyPrefix qs (φ.and bigAndE)).Models ℕ := by
    intro hmodAnd
    apply hnotEx
    intro ρ
    have hwalk : ∀ (rem t : ℕ), t + rem = qs₀.length →
        ∀ ρ' : ℕ → ℕ,
          (applyPrefix (qs.drop t) (φ.and bigAndE)).Realize ℕ ρ' →
          RealizeExistsE (qs.drop t) ((Finset.range t).image ρ') φ ρ' := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ' h
        have hdrop : qs.drop t = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hdrop, applyPrefix_nil, PEFFormula.realize_and] at h
        rw [hdrop, RealizeExistsE]
        exact h.1
      | succ rem ih =>
        intro t ht ρ' h
        have htlt : t < qs.length := by omega
        have htm : t < qs₀.length := by omega
        have hdrop : qs.drop t = qs[t]'htlt :: qs.drop (t + 1) := List.drop_eq_getElem_cons htlt
        have hqst : qs[t]'htlt = ((qs₀[t]'htm).1, t) := by
          simp [qs, res, hqsEq, List.getElem_zipIdx]
        rw [hdrop, hqst] at h ⊢
        have himg (a : ℕ) : insert a ((Finset.range t).image ρ') =
            (Finset.range (t + 1)).image (Function.update ρ' t a) := by
          ext v; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro (rfl | ⟨u, hu, rfl⟩)
            · exact ⟨t, Nat.lt_succ_self t, by simp⟩
            · exact ⟨u, Nat.lt_succ_of_lt hu, by rw [Function.update_of_ne (by omega)]⟩
          · rintro ⟨u, hu, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
            · exact Or.inr ⟨u, hlt, by rw [Function.update_of_ne (by omega)]⟩
            · exact Or.inl (by simp)
        cases hqk : (qs₀[t]'htm).1
        · rw [hqk] at h
          simp only [applyPrefix_cons_all, PEFFormula.realize_all, RealizeExistsE] at h ⊢
          intro a
          rw [himg a]
          exact ih (t + 1) (by omega) (Function.update ρ' t a) (h a)
        · rw [hqk] at h
          simp only [applyPrefix_cons_ex, PEFFormula.realize_ex, RealizeExistsE] at h ⊢
          obtain ⟨a, ha⟩ := h
          -- Extract `∀ u < t, Adj a (ρ' u)` directly from `ha` (since variables `0..t` are never
          -- rebound!)
          have hno_rebind : ∀ (l : List (QKind × ℕ)) (θ : PEFFormula L) (ρ'' : ℕ → ℕ),
              (∀ q ∈ l, t < q.2) →
              (applyPrefix l (φ.and bigAndE)).Realize ℕ ρ'' →
              ∀ u < t, TauCeti.radoGraph.Adj (ρ'' u) (ρ'' t) := by
            intro l
            induction l with
            | nil =>
              intro θ ρ'' _ h' u hu
              simp only [applyPrefix_nil, PEFFormula.realize_and] at h'
              have hgd : (qs.getD t (.all, 0)).1 = .ex := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlt, Option.getD_some,
                  hqst, hqk]
              have hmem : (u, t) ∈ edgePairs := by
                rw [List.mem_flatMap]
                exact ⟨t, List.mem_range.mpr htm, (by
                  simp only [hgd, ↓reduceIte, List.mem_map, List.mem_range]
                  exact ⟨u, hu, rfl⟩)⟩
              exact (hbigAndE_real ρ'').mp h'.2 (u, t) hmem
            | cons q l ihL =>
              intro θ ρ'' hgt h' u hu
              rcases q with ⟨qk', y⟩
              have hyt : t < y := hgt (qk', y) List.mem_cons_self
              have hgt' : ∀ q' ∈ l, t < q'.2 := fun q' hq' => hgt q' (List.mem_cons_of_mem _ hq')
              cases qk'
              · have h1 := ihL θ (Function.update ρ'' y 0) hgt' (h' 0) u hu
                rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h1
              · obtain ⟨b, hb⟩ := h'
                have h1 := ihL θ (Function.update ρ'' y b) hgt' hb u hu
                rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h1
          have hgt_drop : ∀ q ∈ qs.drop (t + 1), t < q.2 := fun q hq => by
            rw [List.mem_iff_getElem] at hq
            obtain ⟨j, hj, rfl⟩ := hq
            rw [List.getElem_drop]
            simp only [qs, res, hqsEq, List.getElem_map, List.getElem_zipIdx, zero_add]
            omega
          have hadj_a : ∀ v ∈ (Finset.range t).image ρ', TauCeti.radoGraph.Adj a v := by
            intro v hv
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
            have hu' := Finset.mem_range.mp hu
            have h1 := hno_rebind (qs.drop (t + 1)) φ (Function.update ρ' t a) hgt_drop ha u hu'
            rw [Function.update_of_ne (by omega), Function.update_self] at h1
            exact (TauCeti.radoGraph.adj_comm _ _).mp h1
          refine ⟨a, hadj_a, ?_⟩
          rw [himg a]
          exact ih (t + 1) (by omega) (Function.update ρ' t a) ha
    simpa using hwalk qs₀.length 0 (Nat.zero_add _) ρ (by simpa using hmodAnd ρ)
  -- 2. `applyPrefix qs bigAndE` is TRUE (Existential plays `y_i` adjacent to all earlier vars!)
  have htrueE : (applyPrefix qs bigAndE).Models ℕ := by
    intro ρ
    have hwalk : ∀ (rem t : ℕ), t + rem = qs₀.length →
        ∀ ρ' : ℕ → ℕ,
          (∀ p ∈ edgePairs, p.2 < t → TauCeti.radoGraph.Adj (ρ' p.1) (ρ' p.2)) →
          (applyPrefix (qs.drop t) bigAndE).Realize ℕ ρ' := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ' hprev
        have hdrop : qs.drop t = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hdrop, applyPrefix_nil, hbigAndE_real]
        intro p hp
        apply hprev p hp
        rw [List.mem_flatMap] at hp
        obtain ⟨i, hi, hp'⟩ := hp
        have hi' := List.mem_range.mp hi
        split_ifs at hp'
        · rw [List.mem_map] at hp'; obtain ⟨u, _, rfl⟩ := hp'; omega
        · simp at hp'
      | succ rem ih =>
        intro t ht ρ' hprev
        have htlt : t < qs.length := by omega
        have hdrop : qs.drop t = qs[t]'htlt :: qs.drop (t + 1) := List.drop_eq_getElem_cons htlt
        have hqst : qs[t]'htlt = ((qs₀[t]'(by omega)).1, t) := by
          simp [qs, res, hqsEq, List.getElem_zipIdx]
        have hp1_lt : ∀ p ∈ edgePairs, p.1 < p.2 := fun p hp => by
          rw [List.mem_flatMap] at hp
          obtain ⟨i, _, hp'⟩ := hp
          split_ifs at hp'
          · rw [List.mem_map] at hp'; obtain ⟨u, hu, rfl⟩ := hp'; exact List.mem_range.mp hu
          · simp at hp'
        rw [hdrop, hqst]
        cases hqk : (qs₀[t]'(by omega)).1
        · intro a
          refine ih (t + 1) (by omega) (Function.update ρ' t a) fun p hp hlt => ?_
          have hne : p.2 ≠ t := by
            intro heq
            rw [List.mem_flatMap] at hp
            obtain ⟨i, _, hp'⟩ := hp
            split_ifs at hp' with hex
            · rw [List.mem_map] at hp'; obtain ⟨u, _, rfl⟩ := hp'
              have : i = t := heq
              subst this
              have hgd : (qs.getD i (.all, 0)).1 = .all := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlt, Option.getD_some,
                  hqst, hqk]
              rw [hgd] at hex; exact absurd hex (by decide)
            · simp at hp'
          have hlt' : p.2 < t := by omega
          have h1lt : p.1 < p.2 := hp1_lt p hp
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hprev p hp hlt'
        · obtain ⟨a, _, ha, _⟩ := (SimpleGraph.hasExtensionProperty_def.mp
            TauCeti.hasExtensionProperty_radoGraph) ((Finset.range t).image ρ') ∅
            (Finset.disjoint_empty_right _)
          refine ⟨a, ih (t + 1) (by omega) (Function.update ρ' t a) fun p hp hlt => ?_⟩
          have h1lt : p.1 < p.2 := hp1_lt p hp
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hprev p hp hlt'
          · rw [heq, Function.update_of_ne (by omega), Function.update_self]
            exact (TauCeti.radoGraph.adj_comm _ _).mp (ha (ρ' p.1)
              (Finset.mem_image.mpr ⟨p.1, Finset.mem_range.mpr (by omega), rfl⟩))
    simpa using hwalk qs₀.length 0 (Nat.zero_add _) ρ fun _ _ h => absurd h (Nat.not_lt_zero _)
  exact ⟨qs, φ, bigAndE, hclAnd, hfalseAnd, hmod, htrueE⟩

/-- **Lemma `lem:random-graph-forall`** (`main.tex:462-479`): on any first-order expansion `B` of
the Random Graph `(ℕ; E)`, if the `∀^N` strategy is not optimal for Universal, then `∨` breaks
on `B`. -/
theorem breaksOr_of_not_allNOptimal {L : Language.{0, 0}} [L.Structure ℕ]
    (hExp : IsFOExpansionOfRandomGraph L) (hNot : ¬ AllNOptimal L) :
    BreaksOr L ℕ := by
  classical
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  obtain ⟨eRel, heRel⟩ := hExp.2 (Language.adj)
  have heAdj : ∀ x y : ℕ, Structure.RelMap eRel ![x, y] ↔ TauCeti.radoGraph.Adj x y := fun x y => by
    exact heRel ![x, y]
  unfold AllNOptimal AllTargetOptimal at hNot
  push Not at hNot
  obtain ⟨qs₀, φ₀, hcl₀, hne⟩ := hNot
  have hdiff₀ : ModelsAllTarget false qs₀ φ₀ ∧ ¬ (applyPrefix qs₀ φ₀).Models ℕ := by
    rcases hne with ⟨hAll, hnotM⟩ | ⟨hnotAll, hm⟩
    · exact ⟨hAll, hnotM⟩
    · exact absurd (fun ρ => realizeAllTarget_of_realize false qs₀ ∅ φ₀ ρ (hm ρ)) hnotAll
  -- Alpha-rename `qs₀` to distinct sequential variables `0, ..., m - 1`
  let m := qs₀.length
  let res := renamePrefixAux id 0 qs₀ φ₀
  obtain ⟨hqsEq, hfvSub, hrealEq, _, hallEq⟩ :=
    renamePrefixAux_spec qs₀ id 0 φ₀ (fun z hz => by rw [hcl₀] at hz; simp at hz)
  let qs := res.1
  let φ := res.2
  have hqs_len : qs.length = m := by simp [qs, res, hqsEq, m]
  have hfv_lt : ∀ z ∈ φ.freeVars, z < m := fun z hz => by
    have := hfvSub hz
    rw [hcl₀] at this
    simp only [Finset.image_empty, Finset.empty_union, Finset.mem_image,
      Finset.mem_range, add_zero] at this
    obtain ⟨k, hk, rfl⟩ := this; exact hk
  have hmodAllN : ModelsAllTarget false qs φ := fun ρ =>
    (hallEq false ∅ (fun _ => 0) ρ fun z hz => by rw [hcl₀] at hz; simp at hz).mpr
      (hdiff₀.1 (fun _ => 0))
  have hnotMod : ¬ (applyPrefix qs φ).Models ℕ := fun hm => hdiff₀.2 fun ρ =>
    (hrealEq ρ (fun _ => 0) fun z hz => by rw [hcl₀] at hz; simp at hz).mp (hm (fun _ => 0))
  -- Insert fresh existential variable `w_i = m + i` immediately before each universal variable `i`!
  let expandPrefix : List (QKind × ℕ) → List (QKind × ℕ) :=
    List.flatMap fun q => if q.1 = .all then [(.ex, m + q.2), q] else [q]
  let qsExt := expandPrefix qs
  -- Disjunct pairs `(u, i)` where `qs[i] = (.all, i)` and `u` is either `m + i` or some `j < i`
  let edgePairs : List (ℕ × ℕ) :=
    (List.range m).flatMap fun i =>
      if (qs.getD i (.ex, 0)).1 = .all then (m + i, i) :: (List.range i).map (·, i) else []
  have hedge_ne : edgePairs ≠ [] := by
    intro hemp
    -- If there are no universal variables at all, `RealizeAllTarget false = Realize`!
    apply hnotMod
    intro ρ
    have htriv : ∀ (rem t : ℕ), t + rem = m →
        ∀ (played : Finset ℕ) (ρ' : ℕ → ℕ),
          RealizeAllTarget false (qs.drop t) played φ ρ' →
          (applyPrefix (qs.drop t) φ).Realize ℕ ρ' := by
      intro rem
      induction rem with
      | zero =>
        intro t ht played ρ' h
        have hdrop : qs.drop t = [] := by rw [List.drop_eq_nil_iff]; omega
        simpa [hdrop, RealizeAllTarget] using h
      | succ rem ih =>
        intro t ht played ρ' h
        have htlt : t < qs.length := by omega
        have htm : t < qs₀.length := by omega
        have hdrop : qs.drop t = qs[t]'htlt :: qs.drop (t + 1) := List.drop_eq_getElem_cons htlt
        have hqst : qs[t]'htlt = ((qs₀[t]'htm).1, t) := by
          simp [qs, res, hqsEq, List.getElem_zipIdx]
        rw [hdrop, hqst] at h ⊢
        cases hqk : (qs₀[t]'htm).1
        · exfalso
          have hgd : (qs.getD t (.ex, 0)).1 = .all := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlt, Option.getD_some,
              hqst, hqk]
          have hmem : (m + t, t) ∈ edgePairs := by
            rw [List.mem_flatMap]
            exact ⟨t, List.mem_range.mpr (by omega), (by
              simp only [hgd, ↓reduceIte, List.mem_cons, true_or])⟩
          rw [hemp] at hmem; simp at hmem
        · rw [hqk] at h
          obtain ⟨a, ha⟩ := h
          exact ⟨a, ih (t + 1) (by omega) (insert a played) (Function.update ρ' t a) ha⟩
    simpa using htriv m 0 (Nat.zero_add _) ∅ ρ (by simpa using hmodAllN ρ)
  let edgeAtom (p : ℕ × ℕ) : PEFFormula L := .rel eRel ![p.1, p.2]
  have hedgeAtom : ∀ (p : ℕ × ℕ) (ρ : ℕ → ℕ),
      (edgeAtom p).Realize ℕ ρ ↔ TauCeti.radoGraph.Adj (ρ p.1) (ρ p.2) := fun p ρ => by
    rw [← heAdj (ρ p.1) (ρ p.2)]
    exact iff_of_eq (congrArg (Structure.RelMap eRel) (by funext i; fin_cases i <;> rfl))
  obtain ⟨p₀, ps₀, hEP₀⟩ := List.exists_cons_of_ne_nil hedge_ne
  let bigOrE : PEFFormula L := pefBigOr (edgeAtom p₀) (ps₀.map edgeAtom)
  have hbigOrE_real : ∀ ρ : ℕ → ℕ,
      bigOrE.Realize ℕ ρ ↔ ∃ p ∈ edgePairs, TauCeti.radoGraph.Adj (ρ p.1) (ρ p.2) := by
    intro ρ
    rw [hEP₀]
    simp only [bigOrE, realize_pefBigOr, List.mem_cons, exists_eq_or_imp, List.mem_map]
    refine or_congr (hedgeAtom p₀ ρ) ?_
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, h⟩; exact ⟨q, hq, (hedgeAtom q ρ).mp h⟩
    · rintro ⟨q, hq, h⟩; exact ⟨edgeAtom q, ⟨q, hq, rfl⟩, (hedgeAtom q ρ).mpr h⟩
  have hmem_qsExt_orig : ∀ i (hi : i < m), ((qs₀[i]'hi).1, i) ∈ qsExt := fun i hi => by
    have hmem : ((qs₀[i]'hi).1, i) ∈ qs := by
      simp only [qs, res, hqsEq, List.mem_map]
      refine ⟨(qs₀[i]'hi, i), ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [m, hi], by simp [List.getElem_zipIdx]⟩
    rw [List.mem_flatMap]
    refine ⟨((qs₀[i]'hi).1, i), hmem, ?_⟩
    split_ifs <;> simp
  have hclOr : (applyPrefix qsExt (φ.or bigOrE)).Closed := by
    rw [closed_applyPrefix_iff']
    intro z hz
    simp only [PEFFormula.freeVars_or, Finset.mem_union] at hz
    rcases hz with h1 | h2
    · have hlt := hfv_lt z h1
      exact ⟨((qs₀[z]'hlt).1, z), hmem_qsExt_orig z hlt, rfl⟩
    · simp only [bigOrE, mem_freeVars_pefBigOr, List.mem_map] at h2
      have hp_bound : ∀ q ∈ edgePairs, (∃ qk ∈ qsExt, qk.2 = q.1) ∧
          (∃ qk ∈ qsExt, qk.2 = q.2) := fun q hq => by
        rw [List.mem_flatMap] at hq
        obtain ⟨i, hi, hq'⟩ := hq
        have hi' := List.mem_range.mp hi
        split_ifs at hq' with hall
        · have hiAll : (qs₀[i]'hi').1 = .all := by
            have hgd : (qs.getD i (.ex, 0)).1 = (qs₀[i]'hi').1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some]
              simp [qs, res, hqsEq, List.getElem_zipIdx]
            rwa [hgd] at hall
          have hmemW : (QKind.ex, m + i) ∈ qsExt := by
            rw [List.mem_flatMap]
            have hm : (QKind.all, i) ∈ qs := by
              simp only [qs, res, hqsEq, List.mem_map]
              refine ⟨(qs₀[i]'hi', i), ?_, by simp [hiAll]⟩
              rw [List.mem_iff_getElem]
              exact ⟨i, by simp [m, hi'], by simp [List.getElem_zipIdx]⟩
            exact ⟨(.all, i), hm, by simp⟩
          rw [List.mem_cons] at hq'
          rcases hq' with rfl | hq''
          · exact ⟨⟨(.ex, m + i), hmemW, rfl⟩, ⟨((qs₀[i]'hi').1, i), hmem_qsExt_orig i hi', rfl⟩⟩
          · rw [List.mem_map] at hq''; obtain ⟨u, hu, rfl⟩ := hq''
            have hu' := List.mem_range.mp hu
            exact ⟨⟨((qs₀[u]'(lt_trans hu' hi')).1, u), hmem_qsExt_orig u (lt_trans hu' hi'),
              rfl⟩,
              ⟨((qs₀[i]'hi').1, i), hmem_qsExt_orig i hi', rfl⟩⟩
        · simp at hq'
      rcases h2 with h0 | ⟨_, ⟨q, hq, rfl⟩, hz0⟩
      · have hb := hp_bound p₀ (hEP₀ ▸ List.mem_cons_self)
        simp only [edgeAtom, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
          true_and] at h0
        obtain ⟨j, rfl⟩ := h0; fin_cases j <;> simp [hb.1, hb.2]
      · have hb := hp_bound q (hEP₀ ▸ List.mem_cons_of_mem _ hq)
        simp only [edgeAtom, PEFFormula.freeVars_rel, Finset.mem_image, Finset.mem_univ,
          true_and] at hz0
        obtain ⟨j, rfl⟩ := hz0; fin_cases j <;> simp [hb.1, hb.2]
  -- 1. `applyPrefix qsExt (φ ∨ bigOrE)` is TRUE
  have htrueOr : (applyPrefix qsExt (φ.or bigOrE)).Models ℕ := by
    intro ρ
    -- Helper: once some disjunct in `bigOrE` is already satisfied on variables `< t` or `m + i < m
    -- + t`,
    -- Existential can play `0` for all remaining existential moves and win `bigOrE`!
    have hwinBigOr : ∀ (rem t : ℕ), t + rem = m →
        ∀ ρ' : ℕ → ℕ,
          (∃ p ∈ edgePairs, p.2 < t ∧ TauCeti.radoGraph.Adj (ρ' p.1) (ρ' p.2)) →
          (applyPrefix (expandPrefix (qs.drop t)) (φ.or bigOrE)).Realize ℕ ρ' := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ' ⟨p, hp, _, hadj⟩
        have hdrop : qs.drop t = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hdrop]; right; exact (hbigOrE_real ρ').mpr ⟨p, hp, hadj⟩
      | succ rem ih =>
        intro t ht ρ' ⟨p, hp, hp2, hadj⟩
        have htlt : t < qs.length := by omega
        have hdrop : qs.drop t = qs[t]'htlt :: qs.drop (t + 1) := List.drop_eq_getElem_cons htlt
        have hqst : qs[t]'htlt = ((qs₀[t]'(by omega)).1, t) := by
          simp [qs, res, hqsEq, List.getElem_zipIdx]
        have hp1_ne : p.1 ≠ t ∧ p.1 ≠ m + t := by
          rw [List.mem_flatMap] at hp
          obtain ⟨i, hi, hp'⟩ := hp
          have hi' := List.mem_range.mp hi
          split_ifs at hp'
          · rw [List.mem_cons] at hp'
            rcases hp' with rfl | hp''
            · omega
            · rw [List.mem_map] at hp''; obtain ⟨u, hu, rfl⟩ := hp''
              have hu' := List.mem_range.mp hu; omega
          · simp at hp'
        rw [hdrop, hqst]
        cases hqk : (qs₀[t]'(by omega)).1
        · simp only [expandPrefix, List.flatMap_cons, ↓reduceIte, List.cons_append,
            List.nil_append, applyPrefix_cons_ex, applyPrefix_cons_all, PEFFormula.realize_ex,
            PEFFormula.realize_all]
          refine ⟨0, fun a => ih (t + 1) (by omega) _ ⟨p, hp, by omega, ?_⟩⟩
          rw [Function.update_of_ne hp1_ne.1, Function.update_of_ne hp1_ne.2,
            Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hadj
        · simp only [expandPrefix, List.flatMap_cons, reduceCtorEq, ↓reduceIte, List.cons_append,
            List.nil_append, applyPrefix_cons_ex, PEFFormula.realize_ex]
          refine ⟨0, ih (t + 1) (by omega) _ ⟨p, hp, by omega, ?_⟩⟩
          rw [Function.update_of_ne hp1_ne.1, Function.update_of_ne (by omega)]
          exact hadj
    have hwalk : ∀ (rem t : ℕ), t + rem = m →
        ∀ ρ' : ℕ → ℕ,
          RealizeAllTarget false (qs.drop t) ((Finset.range t).image ρ') φ ρ' →
          (applyPrefix (expandPrefix (qs.drop t)) (φ.or bigOrE)).Realize ℕ ρ' := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ' h
        have hdrop : qs.drop t = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hdrop] at h ⊢
        left; exact h
      | succ rem ih =>
        intro t ht ρ' h
        have htlt : t < qs.length := by omega
        have htm : t < qs₀.length := by omega
        have hdrop : qs.drop t = qs[t]'htlt :: qs.drop (t + 1) := List.drop_eq_getElem_cons htlt
        have hqst : qs[t]'htlt = ((qs₀[t]'htm).1, t) := by
          simp [qs, res, hqsEq, List.getElem_zipIdx]
        have himg (a : ℕ) : insert a ((Finset.range t).image ρ') =
            (Finset.range (t + 1)).image (Function.update ρ' t a) := by
          ext v; simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range]
          constructor
          · rintro (rfl | ⟨u, hu, rfl⟩)
            · exact ⟨t, Nat.lt_succ_self t, by simp⟩
            · exact ⟨u, Nat.lt_succ_of_lt hu, by rw [Function.update_of_ne (by omega)]⟩
          · rintro ⟨u, hu, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
            · exact Or.inr ⟨u, hlt, by rw [Function.update_of_ne (by omega)]⟩
            · exact Or.inl (by simp)
        rw [hdrop, hqst] at h ⊢
        cases hqk : (qs₀[t]'htm).1
        · rw [hqk] at h
          simp only [expandPrefix, List.flatMap_cons, ↓reduceIte, List.cons_append,
            List.nil_append, applyPrefix_cons_ex, applyPrefix_cons_all, PEFFormula.realize_ex,
            PEFFormula.realize_all]
          -- Pick fresh `w_t` adjacent to ALL previously played original elements `{ρ' j | j < t}`!
          obtain ⟨wt, _, hwt_adj, _⟩ := (SimpleGraph.hasExtensionProperty_def.mp
            TauCeti.hasExtensionProperty_radoGraph) ((Finset.range t).image ρ') ∅
            (Finset.disjoint_empty_right _)
          refine ⟨wt, fun a => ?_⟩
          let ρ1 := Function.update (Function.update ρ' (m + t) wt) t a
          have hgd : (qs.getD t (.ex, 0)).1 = .all := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlt, Option.getD_some,
              hqst, hqk]
          by_cases hvalid : ∀ v ∈ (Finset.range t).image ρ',
              a ≠ v ∧ (TauCeti.radoGraph.Adj a v ↔ false = true)
          · -- Universal played a valid `∀^N` move! Continue following `RealizeAllTarget false`!
            have hnext := h a hvalid
            -- Since variables in `qs.drop (t + 1)` and `φ.freeVars` are all `< m`, updating `m + t`
            -- does not change `RealizeAllTarget` or `(Finset.range (t + 1)).image`!
            have hsame_img : (Finset.range (t + 1)).image ρ1 =
                (Finset.range (t + 1)).image (Function.update ρ' t a) := by
              ext v; simp only [Finset.mem_image, Finset.mem_range]
              refine exists_congr fun u => and_congr_right fun hu => ?_
              by_cases hut : u = t
              · subst hut; simp [ρ1]
              · simp [ρ1, Function.update_of_ne hut, Function.update_of_ne (by omega : u ≠ m + t)]
            have hcongr : ∀ (l : List (QKind × ℕ)) (pl : Finset ℕ) (ρa ρb : ℕ → ℕ),
                (∀ z < m, ρa z = ρb z) →
                (RealizeAllTarget false l pl φ ρa ↔ RealizeAllTarget false l pl φ ρb) := by
              intro l
              induction l with
              | nil => intro _ ρa ρb heq; exact φ.realize_congr fun z hz => heq z (hfv_lt z hz)
              | cons q l ihL =>
                rcases q with ⟨qk', y⟩
                intro pl ρa ρb heq
                cases qk'
                · refine forall_congr' fun c => imp_congr_right fun _ =>
                    ihL (insert c pl) _ _ fun z hz => ?_
                  by_cases hzy : z = y
                  · subst hzy; simp
                  · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]; exact heq z hz
                · refine exists_congr fun c => ihL (insert c pl) _ _ fun z hz => ?_
                  by_cases hzy : z = y
                  · subst hzy; simp
                  · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]; exact heq z hz
            have hnext' : RealizeAllTarget false (qs.drop (t + 1)) ((Finset.range (t + 1)).image ρ1)
                φ ρ1 := by
              rw [hsame_img, ← himg a]
              exact (hcongr _ _ (Function.update ρ' t a) ρ1 fun z hz => by
                by_cases hzt : z = t
                · subst hzt; simp [ρ1]
                · simp [ρ1, Function.update_of_ne hzt,
                    Function.update_of_ne (by omega : z ≠ m + t)]).mp hnext
            exact ih (t + 1) (by omega) ρ1 hnext'
          · -- Universal deviated from `∀^N`! Either `a = ρ' j` (so `E(w_t, a)` holds!)
            -- or `Adj a (ρ' j)` (so `E(j, a)` holds!).
            push Not at hvalid
            obtain ⟨v, hv, hbad⟩ := hvalid
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
            have hj' := Finset.mem_range.mp hj
            by_cases haeq : a = ρ' j
            · have hmem : (m + t, t) ∈ edgePairs := by
                rw [List.mem_flatMap]
                exact ⟨t, List.mem_range.mpr (by omega), (by
                  simp only [hgd, ↓reduceIte, List.mem_cons, true_or])⟩
              refine hwinBigOr rem (t + 1) (by omega) ρ1 ⟨(m + t, t), hmem, Nat.lt_succ_self t, ?_⟩
              have h1 : ρ1 (m + t) = wt := by
                simp [ρ1, Function.update_of_ne (by omega : m + t ≠ t)]
              have h2 : ρ1 t = a := by simp [ρ1]
              rw [h1, h2, haeq]
              exact hwt_adj (ρ' j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
            · have hadj_aj : TauCeti.radoGraph.Adj a (ρ' j) := by
                rcases hbad haeq with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact h1
                · exact absurd h2 (by decide)
              have hmem : (j, t) ∈ edgePairs := by
                rw [List.mem_flatMap]
                exact ⟨t, List.mem_range.mpr (by omega), (by
                  simp only [hgd, ↓reduceIte, List.mem_cons, List.mem_map, List.mem_range]
                  exact Or.inr ⟨j, hj', rfl⟩)⟩
              refine hwinBigOr rem (t + 1) (by omega) ρ1 ⟨(j, t), hmem, Nat.lt_succ_self t, ?_⟩
              have h1 : ρ1 j = ρ' j := by
                simp [ρ1, Function.update_of_ne (by omega : j ≠ t),
                  Function.update_of_ne (by omega : j ≠ m + t)]
              have h2 : ρ1 t = a := by simp [ρ1]
              rw [h1, h2]
              exact (TauCeti.radoGraph.adj_comm _ _).mp hadj_aj
        · rw [hqk] at h
          simp only [expandPrefix, List.flatMap_cons, reduceCtorEq, ↓reduceIte, List.cons_append,
            List.nil_append, applyPrefix_cons_ex, PEFFormula.realize_ex]
          obtain ⟨a, ha⟩ := h
          rw [himg a] at ha
          exact ⟨a, ih (t + 1) (by omega) (Function.update ρ' t a) ha⟩
    simpa [qsExt] using hwalk m 0 (Nat.zero_add _) ρ (by simpa using hmodAllN ρ)
  -- 2. `applyPrefix qsExt φ` is FALSE (fresh `w_i ≥ m` do not appear free in `φ`!)
  have hfalse1 : ¬ (applyPrefix qsExt φ).Models ℕ := by
    intro hmod1
    apply hnotMod
    intro ρ
    have hstrip : ∀ (l : List (QKind × ℕ)) (ρ₁ ρ₂ : ℕ → ℕ),
        (∀ z < m, ρ₁ z = ρ₂ z) →
        (applyPrefix (expandPrefix l) φ).Realize ℕ ρ₁ →
        (applyPrefix l φ).Realize ℕ ρ₂ := by
      intro l
      induction l with
      | nil =>
        intro ρ₁ ρ₂ h h1
        exact (φ.realize_congr fun z hz => h z (hfv_lt z hz)).mp h1
      | cons q l ih =>
        rcases q with ⟨qk, x⟩
        intro ρ₁ ρ₂ h h1
        cases qk
        · simp only [expandPrefix, List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            applyPrefix_cons_ex, applyPrefix_cons_all, PEFFormula.realize_ex,
            PEFFormula.realize_all] at h1
          obtain ⟨w, hw⟩ := h1
          intro a
          refine ih (Function.update (Function.update ρ₁ (m + x) w) x a)
            (Function.update ρ₂ x a) (fun z hz => ?_) (hw a)
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update_of_ne hzx, Function.update_of_ne (by omega : z ≠ m + x), h z hz]
        · simp only [expandPrefix, List.flatMap_cons, reduceCtorEq, ↓reduceIte, List.cons_append,
            List.nil_append, applyPrefix_cons_ex, PEFFormula.realize_ex] at h1
          obtain ⟨a, ha⟩ := h1
          refine ⟨a, ih (Function.update ρ₁ x a) (Function.update ρ₂ x a) (fun z hz => ?_) ha⟩
          by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update_of_ne hzx, h z hz]
    exact hstrip qs ρ ρ (fun _ _ => rfl) (hmod1 ρ)
  -- 3. `applyPrefix qsExt bigOrE` is FALSE (Universal plays every universal `i` non-adjacent to all
  --    previously played elements, both original `j < i` and fresh `w_i`!)
  have hfalse2 : ¬ (applyPrefix qsExt bigOrE).Models ℕ := by
    intro hmod2
    have hwalk : ∀ (rem t : ℕ), t + rem = m →
        ∀ ρ' : ℕ → ℕ,
          (∀ p ∈ edgePairs, p.2 < t → ¬ TauCeti.radoGraph.Adj (ρ' p.1) (ρ' p.2)) →
          ¬ (applyPrefix (expandPrefix (qs.drop t)) bigOrE).Realize ℕ ρ' := by
      intro rem
      induction rem with
      | zero =>
        intro t ht ρ' hprev h
        have hdrop : qs.drop t = [] := by rw [List.drop_eq_nil_iff]; omega
        rw [hdrop] at h
        dsimp only [expandPrefix] at h
        rw [List.flatMap_nil, applyPrefix_nil, hbigOrE_real] at h
        obtain ⟨p, hp, hadj⟩ := h
        apply hprev p hp _ hadj
        rw [List.mem_flatMap] at hp
        obtain ⟨i, hi, hp'⟩ := hp
        have hi' := List.mem_range.mp hi
        split_ifs at hp'
        · rw [List.mem_cons] at hp'
          rcases hp' with rfl | hp''
          · omega
          · rw [List.mem_map] at hp''; obtain ⟨u, _, rfl⟩ := hp''; omega
        · simp at hp'
      | succ rem ih =>
        intro t ht ρ' hprev h
        have htlt : t < qs.length := by omega
        have htm : t < qs₀.length := by omega
        have hdrop : qs.drop t = qs[t]'htlt :: qs.drop (t + 1) := List.drop_eq_getElem_cons htlt
        have hqst : qs[t]'htlt = ((qs₀[t]'htm).1, t) := by
          simp [qs, res, hqsEq, List.getElem_zipIdx]
        have hp1_bounds : ∀ p ∈ edgePairs, p.2 < t → p.1 ≠ t ∧ p.1 ≠ m + t := fun p hp hp2 => by
          rw [List.mem_flatMap] at hp
          obtain ⟨i, hi, hp'⟩ := hp
          have hi' := List.mem_range.mp hi
          split_ifs at hp'
          · rw [List.mem_cons] at hp'
            rcases hp' with rfl | hp''
            · omega
            · rw [List.mem_map] at hp''; obtain ⟨u, hu, rfl⟩ := hp''
              have hu' := List.mem_range.mp hu; omega
          · simp at hp'
        rw [hdrop, hqst] at h
        cases hqk : (qs₀[t]'htm).1
        · rw [hqk] at h
          simp only [expandPrefix, List.flatMap_cons, ↓reduceIte, List.cons_append, List.nil_append,
            applyPrefix_cons_ex, applyPrefix_cons_all, PEFFormula.realize_ex,
            PEFFormula.realize_all] at h
          obtain ⟨wt, hwt⟩ := h
          let prevSet : Finset ℕ := insert wt ((Finset.range t).image ρ')
          obtain ⟨a, _, _, ha_nadj⟩ := (SimpleGraph.hasExtensionProperty_def.mp
            TauCeti.hasExtensionProperty_radoGraph) ∅ prevSet (Finset.disjoint_empty_left _)
          let ρ1 := Function.update (Function.update ρ' (m + t) wt) t a
          refine ih (t + 1) (by omega) ρ1 (fun p hp hp2 => ?_) (hwt a)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hlt | heq
          · have hne := hp1_bounds p hp hlt
            simp only [ρ1, Function.update_of_ne hne.1, Function.update_of_ne hne.2,
              Function.update_of_ne (by omega : p.2 ≠ t),
              Function.update_of_ne (by omega : p.2 ≠ m + t)]
            exact hprev p hp hlt
          · rw [List.mem_flatMap] at hp
            obtain ⟨i, hi, hp'⟩ := hp
            split_ifs at hp'
            · rw [List.mem_cons] at hp'
              rcases hp' with rfl | hp''
              · have hit : i = t := heq
                subst hit
                have h1 : ρ1 (m + i) = wt := by
                  simp [ρ1, Function.update_of_ne (by omega : m + i ≠ i)]
                have h2 : ρ1 i = a := by simp [ρ1]
                rw [h1, h2]
                exact fun hadj => ha_nadj wt (Finset.mem_insert_self _ _)
                  ((TauCeti.radoGraph.adj_comm _ _).mp hadj)
              · rw [List.mem_map] at hp''; obtain ⟨u, hu, rfl⟩ := hp''
                have hit : i = t := heq
                subst hit
                have hu' := List.mem_range.mp hu
                have h1 : ρ1 u = ρ' u := by
                  simp [ρ1, Function.update_of_ne (by omega : u ≠ i),
                    Function.update_of_ne (by omega : u ≠ m + i)]
                have h2 : ρ1 i = a := by simp [ρ1]
                rw [h1, h2]
                exact fun hadj => ha_nadj (ρ' u)
                  (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, rfl⟩))
                  ((TauCeti.radoGraph.adj_comm _ _).mp hadj)
            · simp at hp'
        · rw [hqk] at h
          simp only [expandPrefix, List.flatMap_cons, reduceCtorEq, ↓reduceIte, List.cons_append,
            List.nil_append, applyPrefix_cons_ex, PEFFormula.realize_ex] at h
          obtain ⟨a, ha⟩ := h
          refine ih (t + 1) (by omega) (Function.update ρ' t a) (fun p hp hp2 => ?_) ha
          have hne_t : p.2 ≠ t := by
            intro heq
            rw [List.mem_flatMap] at hp
            obtain ⟨i, hi, hp'⟩ := hp
            split_ifs at hp' with hall
            · rw [List.mem_cons] at hp'
              have hit : i = t := by
                rcases hp' with rfl | hp''
                · exact heq
                · rw [List.mem_map] at hp''; obtain ⟨_, _, rfl⟩ := hp''; exact heq
              subst hit
              have hgd : (qs.getD i (.ex, 0)).1 = .ex := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem htlt, Option.getD_some,
                  hqst, hqk]
              rw [hgd] at hall; exact absurd hall (by decide)
            · simp at hp'
          have hlt : p.2 < t := by omega
          have hne := hp1_bounds p hp hlt
          rw [Function.update_of_ne hne.1, Function.update_of_ne (by omega)]
          exact hprev p hp hlt
    exact hwalk m 0 (Nat.zero_add _) (fun _ => 0) (fun _ _ h => absurd h (Nat.not_lt_zero _))
      (by simpa [qsExt] using hmod2 (fun _ => 0))
  exact ⟨qsExt, φ, bigOrE, hclOr, htrueOr, hfalse1, hfalse2⟩

end RandomGraphBreaking

end Papers.arxiv_2408_13840
