module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hassan Shirdareh Haghighi, Amir
   Mohammad Ghazanfari, Seyed Ali Reza Talebpour Shirazi Fard, "Distinguishing Polynomials of
   Graphs", arXiv:2403.19264v1, https://arxiv.org/abs/2403.19264v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19264.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases

/-!
# Orbits, Similar Colorings, and Multiplicity of Zero (Section 4)

Formalizes Section 4 (Conclusion) of Shirdareh Haghighi, Ghazanfari, and Talebpour Shirazi Fard,
*Distinguishing Polynomials of Graphs* (`arXiv:2403.19264`), using standard Lean axioms:

* Vertex orbits (`SameOrbit`) and their equivalence with `MulAction.orbitRel G.autPermSubgroup V`.
* Similarity of colorings (Definition 4.1): `SimilarColoring`, its equivalence-relation properties,
  and invariance of distinguishing colorings under similarity.
* Example 4.2: similarity on $P_3$, $K_n$, asymmetric graphs, and the three similarity classes of
  distinguishing colorings of $P_4$.
* Theorem 4.3: for any finite graph `G` with `q` orbits, $X^q \mid \mathfrak{D}_G(X)$, so the
  multiplicity of $0$ as a root of $\mathfrak{D}_G(X)$ is at least `q`.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_19264

open Polynomial SimpleGraph

variable {V C C' : Type*}

/-! ### Orbits and Similarity (Definition 4.1) -/

/-- Two vertices `x` and `y` of a graph `G` lie in the same orbit if there is an automorphism
`f : G ≃g G` mapping `x` to `y`. -/
def SameOrbit (G : SimpleGraph V) (x y : V) : Prop :=
  ∃ f : G ≃g G, f x = y

/-- Definitional expansion of `SameOrbit`. -/
lemma sameOrbit_def (G : SimpleGraph V) (x y : V) :
    SameOrbit G x y = ∃ f : G ≃g G, f x = y := by
  unfold SameOrbit; rfl

@[simp]
lemma sameOrbit_iff {G : SimpleGraph V} {x y : V} :
    SameOrbit G x y ↔ ∃ f : G ≃g G, f x = y := by
  unfold SameOrbit; rfl

/-- `SameOrbit G` coincides with the canonical `MulAction.orbitRel` of `G.autPermSubgroup` on
`V`. -/
theorem sameOrbit_iff_orbitRel (G : SimpleGraph V) (x y : V) :
    SameOrbit G x y ↔ MulAction.orbitRel G.autPermSubgroup V x y := by
  rw [sameOrbit_iff, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨⟨f.symm.toEquiv, SimpleGraph.mem_autPermSubgroup_iff.mpr ⟨f.symm, rfl⟩⟩, ?_⟩
    exact f.symm_apply_apply x
  · rintro ⟨⟨σ, hσ⟩, hxy⟩
    obtain ⟨f, hf⟩ := SimpleGraph.mem_autPermSubgroup_iff.mp hσ
    refine ⟨f.symm, ?_⟩
    have hfy : f y = x := by
      have : σ y = x := hxy
      rwa [← hf] at this
    rw [← hfy, RelIso.symm_apply_apply]

/-- `SameOrbit G` is an equivalence relation on `V`. -/
theorem sameOrbit_equivalence (G : SimpleGraph V) : Equivalence (SameOrbit G) where
  refl x := ⟨1, rfl⟩
  symm {x y} := fun ⟨f, hf⟩ ↦ ⟨f.symm, by rw [← hf, RelIso.symm_apply_apply]⟩
  trans {x y z} := fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ⟨f.trans g, by simp [hf, hg]⟩

/-- Two colorings `c : V → C` and `c' : V → C'` of `G` are **similar** if they induce the same
partition on every orbit of `G` (Definition 4.1). -/
def SimilarColoring (G : SimpleGraph V) (c : V → C) (c' : V → C') : Prop :=
  ∀ x y : V, SameOrbit G x y → (c x = c y ↔ c' x = c' y)

/-- Definitional expansion of `SimilarColoring`. -/
lemma similarColoring_def (G : SimpleGraph V) (c : V → C) (c' : V → C') :
    SimilarColoring G c c' = ∀ x y : V, SameOrbit G x y → (c x = c y ↔ c' x = c' y) := by
  unfold SimilarColoring; rfl

@[simp]
lemma similarColoring_iff {G : SimpleGraph V} {c : V → C} {c' : V → C'} :
    SimilarColoring G c c' ↔ ∀ x y : V, SameOrbit G x y → (c x = c y ↔ c' x = c' y) := by
  unfold SimilarColoring; rfl

/-- Similarity of colorings is symmetric (even across different color types). -/
theorem SimilarColoring.symm {G : SimpleGraph V} {c : V → C} {c' : V → C'}
    (h : SimilarColoring G c c') : SimilarColoring G c' c :=
  fun x y hxy ↦ (h x y hxy).symm

/-- Similarity of colorings is transitive (even across different color types). -/
theorem SimilarColoring.trans {G : SimpleGraph V} {C'' : Type*} {c : V → C} {c' : V → C'}
    {c'' : V → C''} (h₁ : SimilarColoring G c c') (h₂ : SimilarColoring G c' c'') :
    SimilarColoring G c c'' :=
  fun x y hxy ↦ (h₁ x y hxy).trans (h₂ x y hxy)

/-- Similarity is an equivalence relation on `V → C`. -/
theorem similarColoring_equivalence (G : SimpleGraph V) (C : Type*) :
    Equivalence (SimilarColoring (C := C) (C' := C) G) where
  refl _ _ _ _ := Iff.rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Similar colorings are simultaneously distinguishing. -/
theorem SimilarColoring.isDistinguishingColoring_iff {G : SimpleGraph V} {c : V → C} {c' : V → C'}
    (h : SimilarColoring G c c') :
    G.IsDistinguishingColoring c ↔ G.IsDistinguishingColoring c' := by
  constructor
  · intro hc φ hφ
    refine hc φ fun v ↦ ?_
    exact ((h (φ v) v ⟨φ.symm, φ.symm_apply_apply v⟩).mpr (hφ v))
  · intro hc' φ hφ
    refine hc' φ fun v ↦ ?_
    exact ((h (φ v) v ⟨φ.symm, φ.symm_apply_apply v⟩).mp (hφ v))

/-! ### Example 4.2 -/

/-- Helper: for `2 ≤ n`, the reversal automorphism of `pathGraph n` is not the identity. -/
private lemma pathGraphRevIso_ne_one' {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.pathGraphRevIso n ≠ 1 := by
  intro h
  have h0 : TauCeti.pathGraphRevIso n ⟨0, by omega⟩ = ⟨0, by omega⟩ := by rw [h]; rfl
  rw [TauCeti.pathGraphRevIso_apply] at h0
  have hval := congrArg Fin.val h0
  simp [Fin.val_rev] at hval
  omega

/-- Helper: for `2 ≤ n`, `SameOrbit (pathGraph n) x y` holds iff `y = x` or `y = x.rev`. -/
private lemma sameOrbit_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) (x y : Fin n) :
    SameOrbit (SimpleGraph.pathGraph n) x y ↔ y = x ∨ y = x.rev := by
  rw [sameOrbit_iff]
  constructor
  · rintro ⟨f, rfl⟩
    rcases SimpleGraph.pathGraph_aut_eq_one_or_rev hn f with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (TauCeti.pathGraphRevIso_apply x)
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨TauCeti.pathGraphRevIso n, TauCeti.pathGraphRevIso_apply x⟩

/-- Helper: for `2 ≤ n`, a coloring of `pathGraph n` is distinguishing iff it is not palindromic. -/
private lemma isDistinguishing_pathGraph_iff {n : ℕ} (hn : 2 ≤ n) {K : Type*} (c : Fin n → K) :
    (SimpleGraph.pathGraph n).IsDistinguishingColoring c ↔ ¬ ∀ i : Fin n, c i.rev = c i := by
  constructor
  · intro hc hsym
    have h1 : TauCeti.pathGraphRevIso n = 1 := hc (TauCeti.pathGraphRevIso n) fun i ↦ by
      rw [TauCeti.pathGraphRevIso_apply]
      exact hsym i
    exact pathGraphRevIso_ne_one' hn h1
  · intro hnsym φ hφ
    rcases SimpleGraph.pathGraph_aut_eq_one_or_rev hn φ with rfl | rfl
    · rfl
    · exfalso
      apply hnsym
      intro i
      simpa [TauCeti.pathGraphRevIso_apply] using hφ i

/-- Example 4.2(1): any two distinguishing colorings of $P_3$ are similar. -/
theorem similarColoring_pathGraph_three {c : Fin 3 → C} {c' : Fin 3 → C'}
    (hc : (SimpleGraph.pathGraph 3).IsDistinguishingColoring c)
    (hc' : (SimpleGraph.pathGraph 3).IsDistinguishingColoring c') :
    SimilarColoring (SimpleGraph.pathGraph 3) c c' := by
  have hne : c 0 ≠ c 2 := by
    intro h02
    have hsym : ∀ i : Fin 3, c i.rev = c i := fun i ↦ by
      fin_cases i
      · exact h02.symm
      · rfl
      · exact h02
    exact (isDistinguishing_pathGraph_iff (by omega : 2 ≤ 3) c).mp hc hsym
  have hne' : c' 0 ≠ c' 2 := by
    intro h02
    have hsym : ∀ i : Fin 3, c' i.rev = c' i := fun i ↦ by
      fin_cases i
      · exact h02.symm
      · rfl
      · exact h02
    exact (isDistinguishing_pathGraph_iff (by omega : 2 ≤ 3) c').mp hc' hsym
  intro x y hxy
  rw [sameOrbit_pathGraph_iff (by omega : 2 ≤ 3)] at hxy
  rcases hxy with rfl | rfl
  · exact iff_of_true rfl rfl
  · fin_cases x
    · exact iff_of_false hne hne'
    · exact iff_of_true rfl rfl
    · exact iff_of_false (Ne.symm hne) (Ne.symm hne')

/-- Example 4.2(2): any two distinguishing colorings of a complete graph are similar. -/
theorem similarColoring_top {c : V → C} {c' : V → C'}
    (hc : (⊤ : SimpleGraph V).IsDistinguishingColoring c)
    (hc' : (⊤ : SimpleGraph V).IsDistinguishingColoring c') :
    SimilarColoring (⊤ : SimpleGraph V) c c' := by
  have hinj := (SimpleGraph.isDistinguishingColoring_top_iff c).mp hc
  have hinj' := (SimpleGraph.isDistinguishingColoring_top_iff c').mp hc'
  intro x y _
  rw [hinj.eq_iff, hinj'.eq_iff]

/-- Example 4.2(3): any two colorings of an asymmetric graph are similar. -/
theorem similarColoring_of_subsingleton_aut {G : SimpleGraph V} [Subsingleton (G ≃g G)]
    (c : V → C) (c' : V → C') :
    SimilarColoring G c c' := by
  intro x y ⟨f, hf⟩
  have h1 : f = 1 := Subsingleton.elim f 1
  subst h1
  change x = y at hf
  subst hf
  exact iff_of_true rfl rfl

/-- Helper: characterization of `SimilarColoring (pathGraph 4) d e` via the two orbits
`{0, 3}` and `{1, 2}`. -/
private lemma similarColoring_pathGraph_four_iff {K K' : Type*}
    (d : Fin 4 → K) (e : Fin 4 → K') :
    SimilarColoring (SimpleGraph.pathGraph 4) d e ↔
      (d 0 = d 3 ↔ e 0 = e 3) ∧ (d 1 = d 2 ↔ e 1 = e 2) := by
  constructor
  · intro h
    refine ⟨h 0 3 ((sameOrbit_pathGraph_iff (by omega) 0 3).mpr (Or.inr rfl)),
      h 1 2 ((sameOrbit_pathGraph_iff (by omega) 1 2).mpr (Or.inr rfl))⟩
  · rintro ⟨h03, h12⟩ x y hxy
    rw [sameOrbit_pathGraph_iff (by omega)] at hxy
    rcases hxy with rfl | rfl
    · exact iff_of_true rfl rfl
    · fin_cases x
      · exact h03
      · exact h12
      · exact ⟨fun h ↦ (h12.mp h.symm).symm, fun h ↦ (h12.mpr h.symm).symm⟩
      · exact ⟨fun h ↦ (h03.mp h.symm).symm, fun h ↦ (h03.mpr h.symm).symm⟩

/-- Helper: a coloring `d` of `pathGraph 4` is distinguishing iff `d 0 ≠ d 3 ∨ d 1 ≠ d 2`. -/
private lemma isDistinguishing_pathGraph_four_iff {K : Type*} (d : Fin 4 → K) :
    (SimpleGraph.pathGraph 4).IsDistinguishingColoring d ↔ d 0 ≠ d 3 ∨ d 1 ≠ d 2 := by
  rw [isDistinguishing_pathGraph_iff (by omega : 2 ≤ 4)]
  constructor
  · intro hnsym
    by_contra h
    push Not at h
    apply hnsym
    intro i
    fin_cases i
    · exact h.1.symm
    · exact h.2.symm
    · exact h.2
    · exact h.1
  · intro h hsym
    rcases h with h03 | h12
    · exact h03 (hsym 0).symm
    · exact h12 (hsym 1).symm

/-- Example 4.2(4): on the path $P_4$, the colorings $c = (0,1,2,3)$, $c' = (0,0,0,2)$,
$c'' = (0,0,1,0)$, and $c''' = (0,1,0,1)$ are all distinguishing; $c$, $c'$, $c''$ are pairwise
non-similar; $c'''$ is similar to $c$; and every distinguishing coloring of $P_4$ is similar to
one of $c$, $c'$, $c''$. -/
theorem example_similarColoring_pathGraph_four.{u} :
    let c    : Fin 4 → Fin 4 := ![0, 1, 2, 3]
    let c'   : Fin 4 → Fin 4 := ![0, 0, 0, 2]
    let c''  : Fin 4 → Fin 4 := ![0, 0, 1, 0]
    let c''' : Fin 4 → Fin 4 := ![0, 1, 0, 1]
    (SimpleGraph.pathGraph 4).IsDistinguishingColoring c ∧
    (SimpleGraph.pathGraph 4).IsDistinguishingColoring c' ∧
    (SimpleGraph.pathGraph 4).IsDistinguishingColoring c'' ∧
    (SimpleGraph.pathGraph 4).IsDistinguishingColoring c''' ∧
    ¬ SimilarColoring (SimpleGraph.pathGraph 4) c c' ∧
    ¬ SimilarColoring (SimpleGraph.pathGraph 4) c c'' ∧
    ¬ SimilarColoring (SimpleGraph.pathGraph 4) c' c'' ∧
    SimilarColoring (SimpleGraph.pathGraph 4) c''' c ∧
    ∀ {K : Type u} (d : Fin 4 → K),
      (SimpleGraph.pathGraph 4).IsDistinguishingColoring d →
      SimilarColoring (SimpleGraph.pathGraph 4) d c ∨
      SimilarColoring (SimpleGraph.pathGraph 4) d c' ∨
      SimilarColoring (SimpleGraph.pathGraph 4) d c'' := by
  intro c c' c'' c'''
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isDistinguishing_pathGraph_four_iff]; left; decide
  · rw [isDistinguishing_pathGraph_four_iff]; left; decide
  · rw [isDistinguishing_pathGraph_four_iff]; right; decide
  · rw [isDistinguishing_pathGraph_four_iff]; left; decide
  · rw [similarColoring_pathGraph_four_iff]; decide
  · rw [similarColoring_pathGraph_four_iff]; decide
  · rw [similarColoring_pathGraph_four_iff]; decide
  · rw [similarColoring_pathGraph_four_iff]; decide
  · intro K d hd
    rw [isDistinguishing_pathGraph_four_iff] at hd
    by_cases h03 : d 0 = d 3
    · have h12 : d 1 ≠ d 2 := hd.resolve_left (not_not.mpr h03)
      right; right
      rw [similarColoring_pathGraph_four_iff]
      exact ⟨iff_of_true h03 rfl, iff_of_false h12 (by decide)⟩
    · by_cases h12 : d 1 = d 2
      · right; left
        rw [similarColoring_pathGraph_four_iff]
        exact ⟨iff_of_false h03 (by decide), iff_of_true h12 rfl⟩
      · left
        rw [similarColoring_pathGraph_four_iff]
        exact ⟨iff_of_false h03 (by decide), iff_of_false h12 (by decide)⟩

/-! ### Theorem 4.3: Multiplicity of Zero and Number of Orbits -/

/-- The equivalence relation induced by a coloring `c` within each orbit of `G`. -/
private def orbitKernel (G : SimpleGraph V) (c : V → C) : V → V → Prop :=
  fun x y ↦ SameOrbit G x y ∧ c x = c y

/-- `orbitKernel G c` is an equivalence relation refining `SameOrbit G`. -/
private lemma orbitKernel_spec (G : SimpleGraph V) (c : V → C) :
    Equivalence (orbitKernel G c) ∧ ∀ x y, orbitKernel G c x y → SameOrbit G x y := by
  refine ⟨⟨?_, ?_, ?_⟩, fun _ _ h ↦ h.1⟩
  · intro x; exact ⟨(sameOrbit_equivalence G).refl x, rfl⟩
  · intro x y h; exact ⟨(sameOrbit_equivalence G).symm h.1, h.2.symm⟩
  · intro x y z h₁ h₂; exact ⟨(sameOrbit_equivalence G).trans h₁.1 h₂.1, h₁.2.trans h₂.2⟩

/-- An orbit-partition profile of `G`: an equivalence relation on `V` refining `SameOrbit G` that
is preserved by no nontrivial automorphism of `G`. -/
private abbrev DistOrbitProfile (G : SimpleGraph V) : Type _ :=
  {r : V → V → Prop //
    Equivalence r ∧ (∀ x y, r x y → SameOrbit G x y) ∧
    (∀ φ : G ≃g G, (∀ v : V, r (φ v) v) → φ = 1)}

/-- A coloring `c` is distinguishing iff its `orbitKernel` is preserved by no nontrivial
automorphism of `G`. -/
private lemma isDistinguishingColoring_iff_orbitKernel (G : SimpleGraph V) (c : V → C) :
    G.IsDistinguishingColoring c ↔
      ∀ φ : G ≃g G, (∀ v : V, orbitKernel G c (φ v) v) → φ = 1 := by
  constructor
  · intro hc φ hφ
    exact hc φ fun v ↦ (hφ v).2
  · intro hk φ hφ
    exact hk φ fun v ↦ ⟨⟨φ.symm, φ.symm_apply_apply v⟩, hφ v⟩

/-- `Polynomial.X` divides `descPochhammer ℤ m` whenever `1 ≤ m`. -/
private lemma X_dvd_descPochhammer {m : ℕ} (hm : 1 ≤ m) :
    Polynomial.X ∣ descPochhammer ℤ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    simp [descPochhammer_succ_right, descPochhammer_zero]
  | succ k ih =>
    rw [descPochhammer_succ_right]
    exact dvd_mul_of_dvd_left ih _

/-- Helper: counting colorings of an orbit `O` inducing a fixed equivalence relation `s` on `O`. -/
private lemma natCard_orbit_colorings {O : Type*} [Finite O] (s : Setoid O) (k : ℕ) :
    Nat.card {g : O → Fin k // ∀ x y : O, g x = g y ↔ s.r x y} =
      k.descFactorial (Nat.card (Quotient s)) := by
  classical
  have : Fintype O := Fintype.ofFinite O
  have : Fintype (Quotient s) := Fintype.ofFinite (Quotient s)
  have heq :
      Nat.card {g : O → Fin k // ∀ x y : O, g x = g y ↔ s.r x y} =
        Nat.card (Quotient s ↪ Fin k) :=
    Nat.card_congr
      { toFun := fun ⟨g, hg⟩ ↦
          ⟨Quotient.lift g (fun x y hxy ↦ (hg x y).mpr hxy), by
            intro q₁ q₂ hq
            refine Quotient.inductionOn₂ q₁ q₂ (fun x y hxy ↦ ?_) hq
            exact Quotient.sound ((hg x y).mp hxy)⟩
        invFun := fun f ↦
          ⟨fun x ↦ f (Quotient.mk s x), fun x y ↦ by
            rw [f.injective.eq_iff, Quotient.eq]⟩
        left_inv := fun ⟨g, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
        right_inv := fun f ↦ by
          ext q
          exact Quotient.inductionOn q fun _ ↦ rfl }
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
    Nat.card_eq_fintype_card]

/-- Theorem 4.3 (divisibility form): for any finite graph `G` with `q` orbits,
$X^q \mid \mathfrak{D}_G(X)$. -/
theorem X_pow_card_orbits_dvd_distinguishingPoly (G : SimpleGraph V) [Fintype V] :
    Polynomial.X ^ Nat.card (MulAction.orbitRel.Quotient G.autPermSubgroup V) ∣
      distinguishingPoly G := by
  classical
  let Q := MulAction.orbitRel.Quotient G.autPermSubgroup V
  have : Fintype Q := Fintype.ofFinite Q
  have : Fintype (DistOrbitProfile G) := Fintype.ofFinite (DistOrbitProfile G)
  let orbSetoid (P : DistOrbitProfile G) (o : Q) :
      Setoid {v : V // Quotient.mk (MulAction.orbitRel G.autPermSubgroup V) v = o} :=
    { r := fun x y ↦ P.1 x.1 y.1
      iseqv := ⟨fun x ↦ P.2.1.refl x.1, fun h ↦ P.2.1.symm h, fun h₁ h₂ ↦ P.2.1.trans h₁ h₂⟩ }
  let blockCount (P : DistOrbitProfile G) (o : Q) : ℕ :=
    Nat.card (Quotient (orbSetoid P o))
  have hblock_pos : ∀ (P : DistOrbitProfile G) (o : Q), 1 ≤ blockCount P o := by
    intro P o
    refine Quotient.inductionOn o fun v₀ ↦ ?_
    have : Nonempty (Quotient (orbSetoid P (Quotient.mk _ v₀))) :=
      ⟨Quotient.mk _ ⟨v₀, rfl⟩⟩
    exact Nat.card_pos
  let R : Polynomial ℤ :=
    ∑ P : DistOrbitProfile G, ∏ o : Q, descPochhammer ℤ (blockCount P o)
  have hR_eq : R = distinguishingPoly G := by
    refine eq_distinguishingPoly_of_eval_nat G R fun k ↦ ?_
    rw [distinguishingCount_eq_natCard, Nat.card_eq_fintype_card]
    have hsum_card :
        Fintype.card {c : V → Fin k // G.IsDistinguishingColoring c} =
          ∑ P : DistOrbitProfile G,
            Fintype.card {c : V → Fin k // orbitKernel G c = P.1} := by
      rw [← Fintype.card_sigma]
      refine Fintype.card_congr
        { toFun := fun ⟨c, hc⟩ ↦
            ⟨⟨orbitKernel G c, (orbitKernel_spec G c).1, (orbitKernel_spec G c).2,
              (isDistinguishingColoring_iff_orbitKernel G c).mp hc⟩, ⟨c, rfl⟩⟩
          invFun := fun ⟨P, ⟨c, hc⟩⟩ ↦
            ⟨c, (isDistinguishingColoring_iff_orbitKernel G c).mpr (hc.symm ▸ P.2.2.2)⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ ↦ by dsimp only; cases hc; rfl }
    have hfiber : ∀ P : DistOrbitProfile G,
        Fintype.card {c : V → Fin k // orbitKernel G c = P.1} =
          ∏ o : Q, k.descFactorial (blockCount P o) := by
      intro P
      have hkernel_iff : ∀ c : V → Fin k,
          orbitKernel G c = P.1 ↔
            ∀ o : Q, ∀ x y : {v : V // Quotient.mk _ v = o}, c x.1 = c y.1 ↔ P.1 x.1 y.1 := by
        intro c
        constructor
        · intro heq o x y
          have horb : SameOrbit G x.1 y.1 := by
            rw [sameOrbit_iff_orbitRel]
            exact Quotient.exact (x.2.trans y.2.symm)
          have hxy := congrFun (congrFun heq x.1) y.1
          simp only [orbitKernel, horb, true_and] at hxy
          exact iff_of_eq hxy
        · intro hall
          funext x y
          apply propext
          constructor
          · rintro ⟨horb, hcx⟩
            have hq : Quotient.mk (MulAction.orbitRel G.autPermSubgroup V) x =
                Quotient.mk (MulAction.orbitRel G.autPermSubgroup V) y :=
              Quotient.sound ((sameOrbit_iff_orbitRel G x y).mp horb)
            exact (hall (Quotient.mk _ y) ⟨x, hq⟩ ⟨y, rfl⟩).mp hcx
          · intro hPxy
            have horb : SameOrbit G x y := P.2.2.1 x y hPxy
            have hq : Quotient.mk (MulAction.orbitRel G.autPermSubgroup V) x =
                Quotient.mk (MulAction.orbitRel G.autPermSubgroup V) y :=
              Quotient.sound ((sameOrbit_iff_orbitRel G x y).mp horb)
            exact ⟨horb, (hall (Quotient.mk _ y) ⟨x, hq⟩ ⟨y, rfl⟩).mpr hPxy⟩
      have heq_pi :
          Fintype.card {c : V → Fin k // orbitKernel G c = P.1} =
            Fintype.card (∀ o : Q,
              {g : {v : V // Quotient.mk _ v = o} → Fin k //
                ∀ x y, g x = g y ↔ (orbSetoid P o).r x y}) :=
        Fintype.card_congr
          { toFun := fun ⟨c, hc⟩ o ↦
              ⟨fun x ↦ c x.1, (hkernel_iff c).mp hc o⟩
            invFun := fun f ↦
              ⟨fun v ↦ (f (Quotient.mk _ v)).1 ⟨v, rfl⟩,
                (hkernel_iff _).mpr fun o x y ↦ by
                  have hx : (f (Quotient.mk _ x.1)).1 ⟨x.1, rfl⟩ = (f o).1 x := by
                    cases x with | mk xv hxv => subst hxv; rfl
                  have hy : (f (Quotient.mk _ y.1)).1 ⟨y.1, rfl⟩ = (f o).1 y := by
                    cases y with | mk yv hyv => subst hyv; rfl
                  rw [hx, hy]
                  exact (f o).2 x y⟩
            left_inv := fun ⟨c, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
            right_inv := fun f ↦ by
              funext o
              apply Subtype.ext
              funext x
              cases x with | mk xv hxv => subst hxv; rfl }
      rw [heq_pi, Fintype.card_pi]
      refine Finset.prod_congr rfl fun o _ ↦ ?_
      rw [← Nat.card_eq_fintype_card]
      exact natCard_orbit_colorings (orbSetoid P o) k
    rw [hsum_card]
    simp_rw [hfiber]
    have heval :
        R.eval (k : ℤ) =
          ∑ P : DistOrbitProfile G,
            ∏ o : Q, (descPochhammer ℤ (blockCount P o)).eval (k : ℤ) := by
      change (Polynomial.evalRingHom (k : ℤ)) R = _
      simp only [R, map_sum, map_prod]
      rfl
    rw [heval, Nat.cast_sum]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun o _ ↦ ?_
    exact descPochhammer_eval_eq_descFactorial ℤ k (blockCount P o)
  rw [← hR_eq, Nat.card_eq_fintype_card (α := Q)]
  refine Finset.dvd_sum fun P _ ↦ ?_
  have hprod : ∏ _o : Q, (Polynomial.X : Polynomial ℤ) = Polynomial.X ^ Fintype.card Q := by
    rw [Finset.prod_const, Finset.card_univ]
  rw [← hprod]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun o _ ↦ X_dvd_descPochhammer (hblock_pos P o)

/-- Theorem 4.3: for any finite graph `G` with `q` orbits, the multiplicity of $0$ as a root of
the distinguishing polynomial $\mathfrak{D}_G(X)$ is at least `q`. -/
theorem card_orbits_le_rootMultiplicity_zero_distinguishingPoly
    (G : SimpleGraph V) [Fintype V] :
    Nat.card (MulAction.orbitRel.Quotient G.autPermSubgroup V) ≤
      (distinguishingPoly G).rootMultiplicity 0 := by
  rw [Polynomial.le_rootMultiplicity_iff (distinguishingPoly_ne_zero G), map_zero, sub_zero]
  exact X_pow_card_orbits_dvd_distinguishingPoly G

end Papers.arxiv_2403_19264

end
