module
/- Source paper attribution (adapted work): "The distilled Vietoris Rips filtration for
   persistent homology and a new memory efficient algorithm" by Musashi Ayrton Koyama, Vanessa
   Robins, Katharine Turner (2024), https://arxiv.org/abs/2412.07805.
   Copyright (c) 2024 The Authors. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/).
   Modifications: adapted into Lean 4 formal statements and proofs; provided without
   warranties, and no endorsement by the original authors is implied. See
   Papers/arxiv_2412_07805/README.md. -/

public import Papers.arxiv_2412_07805.SimplicialHomology

/-!
# Section 2.2: Filtrations, Birth/Death Indices, Persistence Pairs, and Apparent Pairs

This module formalizes Subsection 2.2 (`Persistent Homology`, lines 233–316 of `arxiv_copy.tex`):
- Definition 2.13 (`IsFiltration`),
- Definition 2.14 (`SimplexWiseFiltration`),
- Definition 2.15 (`IsBornAt`, `SimplexGivesBirth`),
- Definition 2.16 (`MergesWithOlder`, `DiesAt`, `SimplexKills`),
- Lemma 2.17 (`boundary_mem_boundaries_iff_simplexGivesBirth`),
- Lemma 2.18 (`boundary_notMem_boundaries_iff_simplexKills`),
- Lemma 2.19 (`xor_simplexKills_or_simplexGivesBirth`),
- Definition 2.20a (`IsPersistencePair`),
- Definition 2.20b (`IsApparentPair` and Bauer's characterization theorem
  `isApparentPair_iff_latestFace_earliestCoface`).
-/

@[expose] public section

namespace Papers.arxiv_2412_07805

open Finset

/-- **Definition 2.13** (`Filtration of simplicial complexes`, `arxiv_copy.tex` lines 238–240):
An indexed family `(K_i)_{i ∈ I}` of simplicial complexes is a filtration if `K_i ≤ K_j` whenever
`i ≤ j`. -/
def IsFiltration {X I : Type*} [Preorder I] (K : I → PreAbstractSimplicialComplex X) : Prop :=
  Monotone K

/-- Concrete producer: any constant family of simplicial complexes is a filtration. -/
theorem isFiltration_const {X I : Type*} [Preorder I] (K₀ : PreAbstractSimplicialComplex X) :
    IsFiltration (fun _ : I => K₀) :=
  monotone_const

/-- **Definition 2.14** (`Simplex-wise filtrations`,
`arxiv_copy.tex` lines 246–250):
A simplex-wise filtration indexed by `{0, ..., m}` starts at `K_0 = ⊥` and adjoins a single new
simplex `σ_i` at each step `i + 1`. -/
structure SimplexWiseFiltration (X : Type*) [DecidableEq X] (m : ℕ) where
  /-- Simplicial complex `K_k` at filtration step `k ∈ {0, ..., m}`. -/
  complex : Fin (m + 1) → PreAbstractSimplicialComplex X
  /-- New simplex `σ_i` adjoined at step `i + 1`. -/
  simplex : Fin m → Finset X
  /-- Base complex `K_0 = ⊥`. -/
  complex_zero : complex 0 = ⊥
  /-- Freshness of `simplex i` prior to step `i + 1`. -/
  simplex_notMem : ∀ i : Fin m, simplex i ∉ complex i.castSucc
  /-- Stepwise update `K_{i+1} = K_i ∪ {σ_i}`. -/
  complex_succ :
    ∀ i : Fin m, (complex i.succ).faces = insert (simplex i) (complex i.castSucc).faces

/-- Concrete producer: the `0`-step empty simplex-wise filtration. -/
def emptySimplexWiseFiltration (X : Type*) [DecidableEq X] : SimplexWiseFiltration X 0 where
  complex := fun _ => ⊥
  simplex := fun i => Fin.elim0 i
  complex_zero := rfl
  simplex_notMem := fun i => Fin.elim0 i
  complex_succ := fun i => Fin.elim0 i

/-- Concrete producer: a `1`-step simplex-wise filtration adjoining a single `0`-simplex `{x}`. -/
def singletonSimplexWiseFiltration {X : Type*} [DecidableEq X] (x : X) :
    SimplexWiseFiltration X 1 where
  complex := Fin.cases ⊥ (fun _ =>
    { faces := {({x} : Finset X)}
      isRelLowerSet_faces := fun {s} hs => by
        rw [Set.mem_singleton_iff] at hs
        subst hs
        refine ⟨Finset.singleton_nonempty x, fun t htx htne => ?_⟩
        rcases Finset.subset_singleton_iff.mp htx with rfl | rfl
        · exact False.elim (Finset.not_nonempty_empty htne)
        · exact Set.mem_singleton ({x} : Finset X) })
  simplex := fun _ => ({x} : Finset X)
  complex_zero := rfl
  simplex_notMem := fun i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    intro h
    exact h
  complex_succ := fun i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    ext s
    change s ∈ ({({x} : Finset X)} : Set (Finset X)) ↔
      s = ({x} : Finset X) ∨ s ∈ (⊥ : PreAbstractSimplicialComplex X).faces
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hs
      exact Or.inl hs
    · rintro (hs | hbot)
      · exact hs
      · exact False.elim hbot

namespace SimplexWiseFiltration

variable {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m)

theorem mem_complex_succ_iff (i : Fin m) (τ : Finset X) :
    τ ∈ F.complex i.succ ↔ τ = F.simplex i ∨ τ ∈ F.complex i.castSucc := by
  change τ ∈ (F.complex i.succ).faces ↔ τ = F.simplex i ∨ τ ∈ (F.complex i.castSucc).faces
  rw [F.complex_succ i, Set.mem_insert_iff]

theorem simplex_mem_succ (i : Fin m) : F.simplex i ∈ F.complex i.succ :=
  (F.mem_complex_succ_iff i (F.simplex i)).mpr (Or.inl rfl)

theorem simplex_nonempty (i : Fin m) : (F.simplex i).Nonempty :=
  ((F.complex i.succ).isRelLowerSet_faces (F.simplex_mem_succ i)).1

theorem complex_castSucc_le_succ (i : Fin m) : F.complex i.castSucc ≤ F.complex i.succ :=
  fun τ hτ => (F.mem_complex_succ_iff i τ).mpr (Or.inr hτ)

/-- Every simplex-wise filtration is a filtration of simplicial complexes. -/
theorem isFiltration : IsFiltration F.complex := by
  refine Fin.monotone_iff_le_succ.mpr ?_
  intro i
  exact F.complex_castSucc_le_succ i

/-- Explicit characterization of the simplices present at stage `k` (`Remark 2.32`,
`K_k = ⋃_{j ≤ k} σ_j`). -/
theorem mem_complex_iff (k : Fin (m + 1)) (τ : Finset X) :
    τ ∈ F.complex k ↔ ∃ i : Fin m, i.succ ≤ k ∧ F.simplex i = τ := by
  induction k using Fin.induction with
  | zero =>
    rw [F.complex_zero]
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨i, hi, _⟩
      exact False.elim (Nat.not_succ_le_zero i.1 hi)
  | succ k ih =>
    rw [F.mem_complex_succ_iff k τ, ih]
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, le_rfl, rfl⟩
      · exact ⟨i, le_trans hi (le_of_lt Fin.castSucc_lt_succ), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases eq_or_lt_of_le hi with heq | hlt
      · left
        have hik : i = k := Fin.succ_injective _ heq
        rw [hik]
      · right
        have hle : i.succ ≤ k.castSucc := Fin.le_castSucc_iff.mpr hlt
        exact ⟨i, hle, rfl⟩

theorem simplex_injective : Function.Injective F.simplex := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hmem : F.simplex i ∈ F.complex j.castSucc := by
      rw [F.mem_complex_iff]
      exact ⟨i, Fin.succ_le_castSucc_iff.mpr hlt, rfl⟩
    rw [hij] at hmem
    exact False.elim (F.simplex_notMem j hmem)
  · rfl
  · have hmem : F.simplex j ∈ F.complex i.castSucc := by
      rw [F.mem_complex_iff]
      exact ⟨j, Fin.succ_le_castSucc_iff.mpr hgt, rfl⟩
    rw [← hij] at hmem
    exact False.elim (F.simplex_notMem i hmem)

/-- Any nonempty proper face of `F.simplex i` is already present in `F.complex i.castSucc`. -/
theorem proper_face_mem_castSucc (i : Fin m) {τ : Finset X} (hτ : τ ⊂ F.simplex i)
    (hne : τ.Nonempty) :
    τ ∈ F.complex i.castSucc := by
  have hmem_succ : τ ∈ F.complex i.succ :=
    ((F.complex i.succ).isRelLowerSet_faces (F.simplex_mem_succ i)).2 hτ.subset hne
  rcases (F.mem_complex_succ_iff i τ).mp hmem_succ with rfl | hmem
  · exact False.elim (hτ.ne rfl)
  · exact hmem

/-- Proper faces always enter strictly earlier than their cofaces in a simplex-wise filtration. -/
theorem lt_of_ssubset {i j : Fin m} (hsub : F.simplex i ⊂ F.simplex j) : i < j := by
  have hmem : F.simplex i ∈ F.complex j.castSucc :=
    F.proper_face_mem_castSucc j hsub (F.simplex_nonempty i)
  obtain ⟨k, hk, hkeq⟩ := (F.mem_complex_iff j.castSucc (F.simplex i)).mp hmem
  have hki : k = i := F.simplex_injective hkeq
  subst hki
  exact Fin.succ_le_castSucc_iff.mp hk

/-- Adding a `q`-simplex at step `i` leaves `chainGroup` unchanged in all degrees `r ≠ q`. -/
theorem chainGroup_succ_eq_of_ne (i : Fin m) {q r : ℕ} (hq : (F.simplex i).card = q + 1)
    (hr : r ≠ q) :
    chainGroup (F.complex i.succ) r = chainGroup (F.complex i.castSucc) r := by
  apply le_antisymm
  · intro c hc τ hτ
    rcases (F.mem_complex_succ_iff i τ.1).mp (hc τ hτ) with heq | hmem
    · exfalso
      have hcard : τ.1.card = q + 1 := heq ▸ hq
      have hrq : r + 1 = q + 1 := τ.2.symm.trans hcard
      exact hr (Nat.succ.inj hrq)
    · exact hmem
  · exact chainGroup_mono (F.complex_castSucc_le_succ i) r

/-- Adding a `q`-simplex at step `i` does not change `B_q` (`boundaries _ q`). -/
theorem boundaries_succ_eq_of_card (i : Fin m) {q : ℕ} (hq : (F.simplex i).card = q + 1) :
    boundaries (F.complex i.succ) q = boundaries (F.complex i.castSucc) q := by
  rw [boundaries_def, boundaries_def, F.chainGroup_succ_eq_of_ne i hq (Nat.succ_ne_self q)]

/-- Decomposition of a `q`-chain in `F.complex i.succ` when `F.simplex i` is a `q`-simplex:
removing the `s`-coordinate yields a chain in `F.complex i.castSucc`. -/
theorem sub_coeff_mem_chainGroup_castSucc (i : Fin m) {q : ℕ} (s : Simplex X q)
    (hs : s.1 = F.simplex i) {c : Chain X q} (hc : c ∈ chainGroup (F.complex i.succ) q) :
    c - c s • simplexChain s ∈ chainGroup (F.complex i.castSucc) q := by
  intro τ hτ
  have hne : (c - c s • simplexChain s) τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
  have hτs : τ ≠ s := by
    intro heq
    subst heq
    simp [simplexChain_def] at hne
  have hcτ_ne : c τ ≠ 0 := by
    intro hc0
    apply hne
    simp [hc0, simplexChain_def, Ne.symm hτs]
  have hmem_succ : τ.1 ∈ F.complex i.succ := hc τ (Finsupp.mem_support_iff.mpr hcτ_ne)
  rcases (F.mem_complex_succ_iff i τ.1).mp hmem_succ with heq | hmem
  · exact False.elim (hτs (Subtype.ext (heq.trans hs.symm)))
  · exact hmem

end SimplexWiseFiltration

/-- **Definition 2.15** (`Birth index`, `arxiv_copy.tex` lines 256–258):
A homology class `γ ∈ H_q(K_j)` is born at index `j` if no earlier `j' < j` has a class mapping
to `γ` under `f_{j'}^j`. -/
def IsBornAt {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m) (q : ℕ)
    (j : Fin (m + 1)) (γ : homology (F.complex j) q) : Prop :=
  ∀ (j' : Fin (m + 1)) (hj' : j' < j) (β : homology (F.complex j') q),
    inducedHomologyMap (F.isFiltration (le_of_lt hj')) q β ≠ γ

/-- **Definition 2.15** (`Giving birth`, `arxiv_copy.tex` line 257):
The simplex `σ_{i+1} = F.simplex i` gives birth to a degree-`q` homology class if some
`γ ∈ H_q(K_{i+1})` is born at `i + 1`. -/
def SimplexGivesBirth {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m)
    (q : ℕ) (i : Fin m) : Prop :=
  ∃ γ : homology (F.complex i.succ) q, IsBornAt F q i.succ γ

/-- Helper predicate for **Definition 2.16**: a class `γ ∈ H_q(K_j)` merges at index `k` with an
older homology class from some `j' < j`. -/
def MergesWithOlder {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m) (q : ℕ)
    (j k : Fin (m + 1)) (γ : homology (F.complex j) q) : Prop :=
  ∃ (hjk : j ≤ k) (j' : Fin (m + 1)) (hj' : j' < j) (β : homology (F.complex j') q),
    inducedHomologyMap (F.isFiltration hjk) q γ =
      inducedHomologyMap (F.isFiltration (le_trans (le_of_lt hj') hjk)) q β

/-- **Definition 2.16** (`Death index`,
`arxiv_copy.tex` lines 260–263):
A homology class `γ ∈ H_q(K_j)` born at `j` dies at `k` if `k` is the smallest index at which `γ`
merges with an older class from some `j' < j`. -/
def DiesAt {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m) (q : ℕ)
    (j k : Fin (m + 1)) (γ : homology (F.complex j) q) : Prop :=
  IsBornAt F q j γ ∧ MergesWithOlder F q j k γ ∧
    ∀ k' : Fin (m + 1), k' < k → ¬ MergesWithOlder F q j k' γ

/-- **Definition 2.16** (`Killing`, `arxiv_copy.tex` lines 262–263):
The simplex `σ_{i+1} = F.simplex i` kills a degree-`q` homology class if some class born at an
earlier index `j` dies at `i + 1`. -/
def SimplexKills {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m) (q : ℕ)
    (i : Fin m) : Prop :=
  ∃ (j : Fin (m + 1)) (γ : homology (F.complex j) q), DiesAt F q j i.succ γ

/-- Degree-`(-1)` boundary group `B_{-1}(K) = im(∂_0^K) ≤ ZMod 2`, used in Lemma 2.17 at `q = 0`. -/
noncomputable def boundariesNegOne {X : Type*} (K : PreAbstractSimplicialComplex X) :
    Submodule (ZMod 2) (ZMod 2) :=
  (chainGroup K 0).map (boundaryZero X)

/-- **Lemma 2.17 at `q = 0`** (`\label{can-only-birth}`, `arxiv_copy.tex` lines 267–274):
For a `0`-simplex `σ_i`, `∂_0(σ_i) ∈ B_{-1}(K_{i-1})` iff `σ_i` gives birth to a degree-`0`
homology class. -/
theorem boundaryZero_mem_iff_simplexGivesBirth {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) (i : Fin m) (s : Simplex X 0) (hs : s.1 = F.simplex i) :
    boundaryZero X (simplexChain s) ∈ boundariesNegOne (F.complex i.castSucc) ↔
      SimplexGivesBirth F 0 i := by
  constructor
  · rintro ⟨c₀, hc₀, hbd⟩
    have hγ_mem : simplexChain s + c₀ ∈ cycles (F.complex i.succ) 0 := by
      refine ⟨Submodule.add_mem _ ?_ ?_, ?_⟩
      · exact simplexChain_mem_chainGroup s (hs ▸ F.simplex_mem_succ i)
      · exact chainGroup_mono (F.complex_castSucc_le_succ i) 0 hc₀
      · change boundaryZero X (simplexChain s + c₀) = 0
        rw [map_add, hbd]
        exact zmod2_add_self _
    refine ⟨homologyMk (simplexChain s + c₀) hγ_mem, ?_⟩
    intro j' hj' β
    refine Submodule.Quotient.induction_on _ β fun ⟨b, hb⟩ hcontra => ?_
    change inducedHomologyMap (F.isFiltration (le_of_lt hj')) 0 (homologyMk b hb) =
      homologyMk (simplexChain s + c₀) hγ_mem at hcontra
    rw [inducedHomologyMap_mk, homologyMk_eq_iff] at hcontra
    rw [F.boundaries_succ_eq_of_card i (hs ▸ s.2)] at hcontra
    have hmem_cast :
        b + (simplexChain s + c₀) ∈ chainGroup (F.complex i.castSucc) 0 :=
      (boundaries_le_cycles (F.complex i.castSucc) 0 hcontra).1
    have hb_cast : b ∈ chainGroup (F.complex i.castSucc) 0 :=
      chainGroup_mono (F.isFiltration (Fin.le_castSucc_iff.mpr hj')) 0 hb.1
    have hbs0 : b s = 0 := by
      by_contra hne
      exact F.simplex_notMem i (hs ▸ hb_cast s (Finsupp.mem_support_iff.mpr hne))
    have hc₀s0 : c₀ s = 0 := by
      by_contra hne
      exact F.simplex_notMem i (hs ▸ hc₀ s (Finsupp.mem_support_iff.mpr hne))
    have heval : (b + (simplexChain s + c₀)) s = 1 := by
      simp [hbs0, hc₀s0]
    have hmem_s : s ∈ (b + (simplexChain s + c₀)).support :=
      Finsupp.mem_support_iff.mpr (heval.symm ▸ one_ne_zero)
    exact F.simplex_notMem i (hs ▸ hmem_cast s hmem_s)
  · rintro ⟨γ, hborn⟩
    revert hborn
    refine Submodule.Quotient.induction_on _ γ fun ⟨c, hc⟩ hborn => ?_
    let c₀ : Chain X 0 := c - c s • simplexChain s
    have hc₀_mem : c₀ ∈ chainGroup (F.complex i.castSucc) 0 :=
      F.sub_coeff_mem_chainGroup_castSucc i s hs hc.1
    have hcs_ne : c s ≠ 0 := by
      intro hcs0
      have hc_eq : c = c₀ := by simp [c₀, hcs0]
      have hc_cast : c ∈ cycles (F.complex i.castSucc) 0 :=
        ⟨hc_eq ▸ hc₀_mem, hc.2⟩
      exact hborn i.castSucc Fin.castSucc_lt_succ (homologyMk c hc_cast) rfl
    have hcs1 : c s = 1 := by
      rcases zmod2_eq_zero_or_one (c s) with h0 | h1
      · exact False.elim (hcs_ne h0)
      · exact h1
    have hc_sum : c = c₀ + simplexChain s := by
      dsimp only [c₀]
      rw [hcs1, one_smul, sub_add_cancel]
    refine ⟨c₀, hc₀_mem, ?_⟩
    have hker : boundaryZero X c = 0 := hc.2
    rw [hc_sum, map_add] at hker
    calc
      boundaryZero X c₀ =
          boundaryZero X c₀ + (boundaryZero X c₀ + boundaryZero X (simplexChain s)) := by
        rw [hker, add_zero]
      _ = boundaryZero X (simplexChain s) := by
        rw [← add_assoc, zmod2_add_self, zero_add]

/-- **Lemma 2.17** (`\label{can-only-birth}`, `arxiv_copy.tex` lines 267–274):
For a `(d + 1)`-simplex `σ_i`, `∂(σ_i) ∈ B_d(K_{i-1})` iff `σ_i` gives birth to a degree-`(d + 1)`
homology class. -/
theorem boundary_mem_boundaries_iff_simplexGivesBirth {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) (d : ℕ) (i : Fin m) (s : Simplex X (d + 1))
    (hs : s.1 = F.simplex i) :
    boundarySucc X d (simplexChain s) ∈ boundaries (F.complex i.castSucc) d ↔
      SimplexGivesBirth F (d + 1) i := by
  constructor
  · rintro ⟨c₀, hc₀, hbd⟩
    have hγ_mem : simplexChain s + c₀ ∈ cycles (F.complex i.succ) (d + 1) := by
      refine ⟨Submodule.add_mem _ ?_ ?_, ?_⟩
      · exact simplexChain_mem_chainGroup s (hs ▸ F.simplex_mem_succ i)
      · exact chainGroup_mono (F.complex_castSucc_le_succ i) (d + 1) hc₀
      · change boundarySucc X d (simplexChain s + c₀) = 0
        rw [map_add, hbd]
        exact zmod2_add_self _
    refine ⟨homologyMk (simplexChain s + c₀) hγ_mem, ?_⟩
    intro j' hj' β
    refine Submodule.Quotient.induction_on _ β fun ⟨b, hb⟩ hcontra => ?_
    change inducedHomologyMap (F.isFiltration (le_of_lt hj')) (d + 1) (homologyMk b hb) =
      homologyMk (simplexChain s + c₀) hγ_mem at hcontra
    rw [inducedHomologyMap_mk, homologyMk_eq_iff] at hcontra
    rw [F.boundaries_succ_eq_of_card i (hs ▸ s.2)] at hcontra
    have hmem_cast :
        b + (simplexChain s + c₀) ∈ chainGroup (F.complex i.castSucc) (d + 1) :=
      (boundaries_le_cycles (F.complex i.castSucc) (d + 1) hcontra).1
    have hb_cast : b ∈ chainGroup (F.complex i.castSucc) (d + 1) :=
      chainGroup_mono (F.isFiltration (Fin.le_castSucc_iff.mpr hj')) (d + 1) hb.1
    have hbs0 : b s = 0 := by
      by_contra hne
      exact F.simplex_notMem i (hs ▸ hb_cast s (Finsupp.mem_support_iff.mpr hne))
    have hc₀s0 : c₀ s = 0 := by
      by_contra hne
      exact F.simplex_notMem i (hs ▸ hc₀ s (Finsupp.mem_support_iff.mpr hne))
    have heval : (b + (simplexChain s + c₀)) s = 1 := by
      simp [hbs0, hc₀s0]
    have hmem_s : s ∈ (b + (simplexChain s + c₀)).support :=
      Finsupp.mem_support_iff.mpr (heval.symm ▸ one_ne_zero)
    exact F.simplex_notMem i (hs ▸ hmem_cast s hmem_s)
  · rintro ⟨γ, hborn⟩
    revert hborn
    refine Submodule.Quotient.induction_on _ γ fun ⟨c, hc⟩ hborn => ?_
    let c₀ : Chain X (d + 1) := c - c s • simplexChain s
    have hc₀_mem : c₀ ∈ chainGroup (F.complex i.castSucc) (d + 1) :=
      F.sub_coeff_mem_chainGroup_castSucc i s hs hc.1
    have hcs_ne : c s ≠ 0 := by
      intro hcs0
      have hc_eq : c = c₀ := by simp [c₀, hcs0]
      have hc_cast : c ∈ cycles (F.complex i.castSucc) (d + 1) :=
        ⟨hc_eq ▸ hc₀_mem, hc.2⟩
      exact hborn i.castSucc Fin.castSucc_lt_succ (homologyMk c hc_cast) rfl
    have hcs1 : c s = 1 := by
      rcases zmod2_eq_zero_or_one (c s) with h0 | h1
      · exact False.elim (hcs_ne h0)
      · exact h1
    have hc_sum : c = c₀ + simplexChain s := by
      dsimp only [c₀]
      rw [hcs1, one_smul, sub_add_cancel]
    refine ⟨c₀, hc₀_mem, ?_⟩
    have hker : boundarySucc X d c = 0 := hc.2
    rw [hc_sum, map_add] at hker
    calc
      boundarySucc X d c₀ =
          boundarySucc X d c₀ + (boundarySucc X d c₀ + boundarySucc X d (simplexChain s)) := by
        rw [hker, add_zero]
      _ = boundarySucc X d (simplexChain s) := by
        rw [← add_assoc, zmod2_add_self, zero_add]

/-- **Lemma 2.18** (`\label{can-only-kill}`, `arxiv_copy.tex` lines 276–283):
For a `(d + 1)`-simplex `σ_i`, `∂(σ_i) ∉ B_d(K_{i-1})` iff `σ_i` kills a degree-`d` homology
class. -/
theorem boundary_notMem_boundaries_iff_simplexKills {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) (d : ℕ) (i : Fin m) (s : Simplex X (d + 1))
    (hs : s.1 = F.simplex i) :
    boundarySucc X d (simplexChain s) ∉ boundaries (F.complex i.castSucc) d ↔
      SimplexKills F d i := by
  classical
  constructor
  · intro hnot
    have hbd_mem_cast :
        boundarySucc X d (simplexChain s) ∈ cycles (F.complex i.castSucc) d := by
      refine ⟨?_, boundarySucc_mem_boundaryKer d (simplexChain s)⟩
      intro τ hτ
      have hne : boundarySucc X d (simplexChain s) τ ≠ 0 := Finsupp.mem_support_iff.mp hτ
      rw [boundarySucc_simplexChain_apply] at hne
      have hsub : τ.1 ⊆ s.1 := by
        by_contra hnsub
        simp [hnsub] at hne
      have hssub : τ.1 ⊂ F.simplex i := by
        rw [← hs, Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, fun heq => ?_⟩
        have hcard := congrArg Finset.card heq
        rw [τ.2, s.2] at hcard
        omega
      exact F.proper_face_mem_castSucc i hssub τ.nonempty
    let α : homology (F.complex i.castSucc) d :=
      homologyMk (boundarySucc X d (simplexChain s)) hbd_mem_cast
    have hα_ne : α ≠ 0 := fun h0 =>
      hnot ((homologyMk_eq_zero_iff _ hbd_mem_cast).mp h0)
    let P : ℕ → Prop := fun r =>
      ∃ (hr : r < m + 1) (hri : (⟨r, hr⟩ : Fin (m + 1)) ≤ i.castSucc),
        ∃ β : homology (F.complex ⟨r, hr⟩) d,
          inducedHomologyMap (F.isFiltration hri) d β = α
    have hex : ∃ r, P r :=
      ⟨i.castSucc.1, i.castSucc.2, le_rfl, α, by simp⟩
    let r₀ : ℕ := Nat.find hex
    obtain ⟨hr₀, hri₀, γ, hγ_eq⟩ := Nat.find_spec hex
    let j : Fin (m + 1) := ⟨r₀, hr₀⟩
    have hj_pos : (0 : Fin (m + 1)) < j := by
      rw [Fin.lt_def]
      change 0 < r₀
      by_contra hle0
      have hr0 : r₀ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_gt hle0)
      have hj0 : j = 0 := Fin.ext hr0
      have hsub : Subsingleton (homology (F.complex j) d) := by
        rw [hj0, F.complex_zero]
        exact homology_bot_subsingleton d
      have hγ0 : γ = 0 := Subsingleton.elim γ 0
      rw [hγ0, map_zero] at hγ_eq
      exact hα_ne hγ_eq.symm
    have hborn : IsBornAt F d j γ := by
      intro j' hj' β hβeq
      have hlt : j'.1 < r₀ := hj'
      apply Nat.find_min hex hlt
      refine ⟨j'.2, le_trans (le_of_lt hj') hri₀, β, ?_⟩
      have hcomp :=
        LinearMap.congr_fun
          (inducedHomologyMap_comp
            (F.isFiltration (le_of_lt hj')) (F.isFiltration hri₀) d) β
      change inducedHomologyMap (F.isFiltration hri₀) d
          (inducedHomologyMap (F.isFiltration (le_of_lt hj')) d β) =
        inducedHomologyMap (F.isFiltration (le_trans (le_of_lt hj') hri₀)) d β at hcomp
      rw [← hcomp, hβeq]
      exact hγ_eq
    have hmerge_succ : MergesWithOlder F d j i.succ γ := by
      refine ⟨le_trans hri₀ (le_of_lt Fin.castSucc_lt_succ), 0, hj_pos, 0, ?_⟩
      rw [map_zero]
      have hcomp :=
        LinearMap.congr_fun
          (inducedHomologyMap_comp
            (F.isFiltration hri₀) (F.complex_castSucc_le_succ i) d) γ
      change inducedHomologyMap (F.complex_castSucc_le_succ i) d
          (inducedHomologyMap (F.isFiltration hri₀) d γ) =
        inducedHomologyMap
          (le_trans (F.isFiltration hri₀) (F.complex_castSucc_le_succ i)) d γ at hcomp
      rw [← hcomp, hγ_eq, inducedHomologyMap_mk, homologyMk_eq_zero_iff]
      exact ⟨simplexChain s, simplexChain_mem_chainGroup s (hs ▸ F.simplex_mem_succ i), rfl⟩
    refine ⟨j, γ, hborn, hmerge_succ, ?_⟩
    intro k' hk' ⟨hjk', j', hj', β, hmerge_k'⟩
    have hk'_le : k' ≤ i.castSucc := Fin.le_castSucc_iff.mpr hk'
    have hlt : j'.1 < r₀ := hj'
    apply Nat.find_min hex hlt
    refine ⟨j'.2, le_trans (le_trans (le_of_lt hj') hjk') hk'_le, β, ?_⟩
    have h1 :=
      LinearMap.congr_fun
        (inducedHomologyMap_comp
          (F.isFiltration (le_trans (le_of_lt hj') hjk')) (F.isFiltration hk'_le) d) β
    have h2 :=
      LinearMap.congr_fun
        (inducedHomologyMap_comp
          (F.isFiltration hjk') (F.isFiltration hk'_le) d) γ
    change inducedHomologyMap (F.isFiltration hk'_le) d
        (inducedHomologyMap (F.isFiltration (le_trans (le_of_lt hj') hjk')) d β) = _ at h1
    change inducedHomologyMap (F.isFiltration hk'_le) d
        (inducedHomologyMap (F.isFiltration hjk') d γ) =
      inducedHomologyMap (F.isFiltration hri₀) d γ at h2
    rw [← h1, ← hmerge_k', h2, hγ_eq]
  · rintro ⟨j, γ, hborn, hmerge, hnot_before⟩ ⟨c₀, hc₀, hbd⟩
    obtain ⟨hji_succ, j', hj', β, heq_succ⟩ := hmerge
    have hji_lt : j < i.succ := by
      rcases eq_or_lt_of_le hji_succ with rfl | hlt
      · have hid : inducedHomologyMap (F.isFiltration hji_succ) d γ = γ := by simp
        rw [hid] at heq_succ
        exact False.elim (hborn j' hj' β heq_succ.symm)
      · exact hlt
    have hji_le : j ≤ i.castSucc := Fin.le_castSucc_iff.mpr hji_lt
    apply hnot_before i.castSucc Fin.castSucc_lt_succ
    refine ⟨hji_le, j', hj', β, ?_⟩
    revert heq_succ
    refine Submodule.Quotient.induction_on _ γ fun ⟨cg, hcg⟩ => ?_
    refine Submodule.Quotient.induction_on _ β fun ⟨cb, hcb⟩ heq_succ => ?_
    change inducedHomologyMap (F.isFiltration hji_le) d (homologyMk cg hcg) =
      inducedHomologyMap (F.isFiltration (le_trans (le_of_lt hj') hji_le)) d (homologyMk cb hcb)
    rw [inducedHomologyMap_mk, inducedHomologyMap_mk, homologyMk_eq_iff]
    change inducedHomologyMap (F.isFiltration hji_succ) d (homologyMk cg hcg) =
      inducedHomologyMap (F.isFiltration (le_trans (le_of_lt hj') hji_succ)) d
        (homologyMk cb hcb) at heq_succ
    rw [inducedHomologyMap_mk, inducedHomologyMap_mk, homologyMk_eq_iff] at heq_succ
    obtain ⟨w, hw, hw_bd⟩ := heq_succ
    let w₀ : Chain X (d + 1) := w - w s • simplexChain s
    have hw₀_mem : w₀ ∈ chainGroup (F.complex i.castSucc) (d + 1) :=
      F.sub_coeff_mem_chainGroup_castSucc i s hs hw
    refine ⟨w₀ + w s • c₀, Submodule.add_mem _ hw₀_mem (Submodule.smul_mem _ _ hc₀), ?_⟩
    have hw_eq : w = w₀ + w s • simplexChain s := by
      dsimp only [w₀]
      rw [sub_add_cancel]
    rw [map_add, map_smul, hbd, ← map_smul, ← map_add, ← hw_eq, hw_bd]

/-- **Lemma 2.19** (`\label{can-only-birth-or-kill}`, `arxiv_copy.tex` lines 285–298):
For every `(d + 1)`-simplex `σ_i` in a simplex-wise filtration, exactly one of the following
occurs: `σ_i` kills a homology class of degree `d`, or `σ_i` gives birth to a homology class of
degree `d + 1`. -/
theorem xor_simplexKills_or_simplexGivesBirth {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) (d : ℕ) (i : Fin m)
    (hcard : (F.simplex i).card = d + 2) :
    Xor (SimplexKills F d i) (SimplexGivesBirth F (d + 1) i) := by
  let s : Simplex X (d + 1) := ⟨F.simplex i, hcard⟩
  have hbirth := boundary_mem_boundaries_iff_simplexGivesBirth F d i s rfl
  have hkill := boundary_notMem_boundaries_iff_simplexKills F d i s rfl
  by_cases hmem : boundarySucc X d (simplexChain s) ∈ boundaries (F.complex i.castSucc) d
  · right
    exact ⟨hbirth.mp hmem, fun hk => hkill.mpr hk hmem⟩
  · left
    exact ⟨hkill.mp hmem, fun hb => hmem (hbirth.mpr hb)⟩

/-- **Definition 2.20a** (`Persistence pair`, `arxiv_copy.tex` lines 300–302):
`(i, j)` (corresponding to simplices `(F.simplex i, F.simplex j)`) is a degree-`q` persistence pair
if some homology class `γ ∈ H_q(K_{i+1})` was born at `i + 1` and died at `j + 1`. -/
def IsPersistencePair {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m)
    (q : ℕ) (i j : Fin m) : Prop :=
  ∃ γ : homology (F.complex i.succ) q, IsBornAt F q i.succ γ ∧ DiesAt F q i.succ j.succ γ

/-- Condition 1 of **Definition 2.20b** (`arxiv_copy.tex` line 310):
Out of all proper faces of `F.simplex j`, `F.simplex i` appears latest in the filtration. -/
def IsLatestProperFace {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m)
    (i j : Fin m) : Prop :=
  F.simplex i ⊂ F.simplex j ∧ ∀ k : Fin m, F.simplex k ⊂ F.simplex j → k ≤ i

/-- Condition 2 of **Definition 2.20b** (`arxiv_copy.tex` line 312):
Out of all proper cofaces of `F.simplex i`, `F.simplex j` appears earliest in the filtration. -/
def IsEarliestProperCoface {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m)
    (i j : Fin m) : Prop :=
  F.simplex i ⊂ F.simplex j ∧ ∀ k : Fin m, F.simplex i ⊂ F.simplex k → j ≤ k

/-- **Definition 2.20b** (`Apparent pair`, `arxiv_copy.tex` lines 306–315):
A degree-`q` persistence pair `(i, j)` in a simplex-wise filtration is an apparent pair if
`F.simplex i` is the latest proper face of `F.simplex j` and `F.simplex j` is the earliest proper
coface of `F.simplex i`. -/
def IsApparentPair {X : Type*} [DecidableEq X] {m : ℕ} (F : SimplexWiseFiltration X m)
    (q : ℕ) (i j : Fin m) : Prop :=
  IsPersistencePair F q i j ∧ IsLatestProperFace F i j ∧ IsEarliestProperCoface F i j

/-- In any simplex-wise filtration, if `F.simplex i` is the latest proper face of `F.simplex j`,
then `F.simplex j` automatically covers `F.simplex i` (`card = card + 1`). -/
theorem card_eq_add_one_of_isLatestProperFace {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) {i j : Fin m} (hlat : IsLatestProperFace F i j) :
    (F.simplex j).card = (F.simplex i).card + 1 := by
  have hlt_card : (F.simplex i).card < (F.simplex j).card := Finset.card_lt_card hlat.1
  by_contra hne
  have hgt1 : 1 < (F.simplex j \ F.simplex i).card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hlat.1.subset]
    omega
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt1
  have hu_j : u ∈ F.simplex j := (Finset.mem_sdiff.mp hu).1
  have hu_ni : u ∉ F.simplex i := (Finset.mem_sdiff.mp hu).2
  have hv_j : v ∈ F.simplex j := (Finset.mem_sdiff.mp hv).1
  have hv_ni : v ∉ F.simplex i := (Finset.mem_sdiff.mp hv).2
  let η : Finset X := insert u (F.simplex i)
  have hη_ssub_j : η ⊂ F.simplex j := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.insert_subset hu_j hlat.1.subset, fun heq => ?_⟩
    have hv_mem : v ∈ η := heq ▸ hv_j
    rcases Finset.mem_insert.mp hv_mem with rfl | hvi
    · exact huv rfl
    · exact hv_ni hvi
  have hη_mem : η ∈ F.complex j.castSucc :=
    F.proper_face_mem_castSucc j hη_ssub_j (Finset.insert_nonempty u _)
  obtain ⟨k, _, hk_eq⟩ := (F.mem_complex_iff j.castSucc η).mp hη_mem
  have hi_ssub_k : F.simplex i ⊂ F.simplex k := by
    rw [hk_eq, Finset.ssubset_iff_subset_ne]
    exact ⟨Finset.subset_insert u _, fun heq => hu_ni (heq ▸ Finset.mem_insert_self u _)⟩
  have hik : i < k := F.lt_of_ssubset hi_ssub_k
  exact Nat.not_le_of_gt hik (hlat.2 k (hk_eq ▸ hη_ssub_j))

/-- **Bauer's Apparent Pair Lemma**: any pair `(i, j)` satisfying `IsLatestProperFace F i j` and
`IsEarliestProperCoface F i j` with `(F.simplex i).card = q + 1` is automatically a degree-`q`
persistence pair (and hence an apparent pair). -/
theorem isPersistencePair_of_latestFace_earliestCoface {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) {q : ℕ} {i j : Fin m}
    (hcard_i : (F.simplex i).card = q + 1)
    (hlat : IsLatestProperFace F i j) (hearl : IsEarliestProperCoface F i j) :
    IsPersistencePair F q i j := by
  have hcard_j : (F.simplex j).card = q + 2 := by
    rw [card_eq_add_one_of_isLatestProperFace F hlat, hcard_i]
  let s_i : Simplex X q := ⟨F.simplex i, hcard_i⟩
  let s_j : Simplex X (q + 1) := ⟨F.simplex j, hcard_j⟩
  let γ_c : Chain X q := boundarySucc X q (simplexChain s_j)
  have hγ_chain : γ_c ∈ chainGroup (F.complex i.succ) q := by
    intro ρ hρ
    have hne : γ_c ρ ≠ 0 := Finsupp.mem_support_iff.mp hρ
    change boundarySucc X q (simplexChain s_j) ρ ≠ 0 at hne
    rw [boundarySucc_simplexChain_apply] at hne
    have hsub : ρ.1 ⊆ F.simplex j := by
      by_contra hnsub
      have hnsub' : ¬ ρ.1 ⊆ s_j.1 := hnsub
      simp [hnsub'] at hne
    have hssub : ρ.1 ⊂ F.simplex j := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub, fun heq => ?_⟩
      have hc := congrArg Finset.card heq
      rw [ρ.2, hcard_j] at hc
      omega
    have hρ_mem_j : ρ.1 ∈ F.complex j.castSucc :=
      F.proper_face_mem_castSucc j hssub ρ.nonempty
    obtain ⟨k, _, hk_eq⟩ := (F.mem_complex_iff j.castSucc ρ.1).mp hρ_mem_j
    have hkle : k ≤ i := hlat.2 k (hk_eq ▸ hssub)
    exact (F.mem_complex_iff i.succ ρ.1).mpr ⟨k, Fin.succ_le_succ_iff.mpr hkle, hk_eq⟩
  have hγ_cyc : γ_c ∈ cycles (F.complex i.succ) q :=
    ⟨hγ_chain, boundarySucc_mem_boundaryKer q (simplexChain s_j)⟩
  let γ : homology (F.complex i.succ) q := homologyMk γ_c hγ_cyc
  have hγ_eval_si : γ_c s_i = 1 := by
    change boundarySucc X q (simplexChain s_j) s_i = 1
    rw [boundarySucc_simplexChain_apply]
    have hsub_ij : s_i.1 ⊆ s_j.1 := hlat.1.subset
    simp [hsub_ij]
  have hborn : IsBornAt F q i.succ γ := by
    intro j' hj' β
    refine Submodule.Quotient.induction_on _ β fun ⟨b, hb⟩ hcontra => ?_
    change inducedHomologyMap (F.isFiltration (le_of_lt hj')) q (homologyMk b hb) =
      homologyMk γ_c hγ_cyc at hcontra
    rw [inducedHomologyMap_mk, homologyMk_eq_iff] at hcontra
    rw [F.boundaries_succ_eq_of_card i hcard_i] at hcontra
    have hmem_cast : b + γ_c ∈ chainGroup (F.complex i.castSucc) q :=
      (boundaries_le_cycles (F.complex i.castSucc) q hcontra).1
    have hb_cast : b ∈ chainGroup (F.complex i.castSucc) q :=
      chainGroup_mono (F.isFiltration (Fin.le_castSucc_iff.mpr hj')) q hb.1
    have hbs0 : b s_i = 0 := by
      by_contra hne
      exact F.simplex_notMem i (hb_cast s_i (Finsupp.mem_support_iff.mpr hne))
    have heval : (b + γ_c) s_i = 1 := by
      rw [Finsupp.add_apply, hbs0, hγ_eval_si, zero_add]
    have hmem_s : s_i ∈ (b + γ_c).support :=
      Finsupp.mem_support_iff.mpr (heval.symm ▸ one_ne_zero)
    exact F.simplex_notMem i (hmem_cast s_i hmem_s)
  have hij_lt : i < j := F.lt_of_ssubset hlat.1
  have hij_succ_le : i.succ ≤ j.succ := Fin.succ_le_succ_iff.mpr (le_of_lt hij_lt)
  have hmerge_j : MergesWithOlder F q i.succ j.succ γ := by
    refine ⟨hij_succ_le, 0, Fin.succ_pos i, 0, ?_⟩
    rw [map_zero, inducedHomologyMap_mk, homologyMk_eq_zero_iff]
    exact ⟨simplexChain s_j, simplexChain_mem_chainGroup s_j (F.simplex_mem_succ j), rfl⟩
  refine ⟨γ, hborn, hborn, hmerge_j, ?_⟩
  intro k' hk' ⟨hik', j', hj', β, hmerge_k'⟩
  revert hmerge_k'
  refine Submodule.Quotient.induction_on _ β fun ⟨b, hb⟩ hmerge_k' => ?_
  change inducedHomologyMap (F.isFiltration hik') q (homologyMk γ_c hγ_cyc) =
    inducedHomologyMap (F.isFiltration (le_trans (le_of_lt hj') hik')) q
      (homologyMk b hb) at hmerge_k'
  rw [inducedHomologyMap_mk, inducedHomologyMap_mk, homologyMk_eq_iff] at hmerge_k'
  obtain ⟨d, hd, hd_bd⟩ := hmerge_k'
  have hb_cast : b ∈ chainGroup (F.complex i.castSucc) q :=
    chainGroup_mono (F.isFiltration (Fin.le_castSucc_iff.mpr hj')) q hb.1
  have hbs0 : b s_i = 0 := by
    by_contra hne
    exact F.simplex_notMem i (hb_cast s_i (Finsupp.mem_support_iff.mpr hne))
  have hbd_si : boundarySucc X q d s_i = 1 := by
    rw [hd_bd, Finsupp.add_apply, hγ_eval_si, hbs0, add_zero]
  have hex_supp : ∃ ν ∈ d.support, boundarySucc X q (simplexChain ν) s_i ≠ 0 := by
    by_contra hall
    have hall' : ∀ ν ∈ d.support, boundarySucc X q (simplexChain ν) s_i = 0 := by
      intro ν hν
      by_contra hne
      exact hall ⟨ν, hν, hne⟩
    have hzero : boundarySucc X q d s_i = 0 := by
      have hd_sum : d = ∑ ν ∈ d.support, d ν • simplexChain ν := by
        ext ρ
        rw [finset_sum_finsupp_apply]
        by_cases hρ : ρ ∈ d.support
        · rw [Finset.sum_eq_single ρ]
          · simp [simplexChain_def]
          · intro ν _ hνρ
            simp [simplexChain_def, Ne.symm hνρ]
          · intro habs
            exact False.elim (habs hρ)
        · rw [Finset.sum_eq_zero]
          · exact Finsupp.notMem_support_iff.mp hρ
          · intro ν hν
            have hνρ : ν ≠ ρ := fun heq => hρ (heq ▸ hν)
            simp [simplexChain_def, hνρ]
      rw [hd_sum, map_sum, finset_sum_finsupp_apply]
      apply Finset.sum_eq_zero
      intro ν hν
      rw [map_smul, Finsupp.smul_apply, hall' ν hν, smul_zero]
    rw [hzero] at hbd_si
    exact absurd hbd_si (by decide)
  obtain ⟨ν, hν_supp, hν_ne⟩ := hex_supp
  rw [boundarySucc_simplexChain_apply] at hν_ne
  have hsub_ν : F.simplex i ⊆ ν.1 := by
    by_contra hnsub
    have hnsub' : ¬ s_i.1 ⊆ ν.1 := hnsub
    simp [hnsub'] at hν_ne
  have hssub_ν : F.simplex i ⊂ ν.1 := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub_ν, fun heq => ?_⟩
    have hc := congrArg Finset.card heq
    rw [hcard_i, ν.2] at hc
    omega
  have hk'_le : k' ≤ j.castSucc := Fin.le_castSucc_iff.mpr hk'
  have hν_mem : ν.1 ∈ F.complex j.castSucc :=
    chainGroup_mono (F.isFiltration hk'_le) (q + 1) hd ν hν_supp
  obtain ⟨k, hk_le, hk_eq⟩ := (F.mem_complex_iff j.castSucc ν.1).mp hν_mem
  have hkj : k < j := Fin.succ_le_castSucc_iff.mp hk_le
  exact Nat.not_le_of_gt hkj (hearl.2 k (hk_eq ▸ hssub_ν))

/-- Characterization of `IsApparentPair`: for a `q`-simplex `F.simplex i`, `(i, j)` is a degree-`q`
apparent pair iff `IsLatestProperFace F i j` and `IsEarliestProperCoface F i j`. -/
theorem isApparentPair_iff_latestFace_earliestCoface {X : Type*} [DecidableEq X] {m : ℕ}
    (F : SimplexWiseFiltration X m) {q : ℕ} {i j : Fin m}
    (hcard_i : (F.simplex i).card = q + 1) :
    IsApparentPair F q i j ↔ IsLatestProperFace F i j ∧ IsEarliestProperCoface F i j :=
  ⟨fun h => h.2,
    fun ⟨hlat, hearl⟩ => ⟨isPersistencePair_of_latestFace_earliestCoface F hcard_i hlat hearl,
      hlat, hearl⟩⟩

end Papers.arxiv_2412_07805
