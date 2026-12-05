module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Perfect
public import Papers.arxiv_2405_11148.C0Cocycles

import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.LatticeIsomorphism.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Topology.Baire.Lemmas

/-!
# Section 3: Combinatorial Construction of the Renorming Map

Formalizes Section 3 (and the SOT second-countability remark of Section 1) of Timur Oikhberg and
Mary Angelica Tursi, *Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`.

## Main declarations

- `tupleAct`, `tupleSlice`, `prefixTuple`, `orbitClosure`, `isLocallyEquicontinuous_tupleAct`,
  `mem_orbitClosure_iff_orbitClosure_eq`, `ptOrbitClosure`, `ptOrbitClosure_eq_iff`,
  `noIsolatedPoints_of_orbit_nowhereDense`, `exists_dense_seq_disjoint_orbitClosure`
- `secondCountable_latticeIsometry_c0`, `exists_countable_dense_subgroup`,
  `continuous_latticeHomeomorph_eval`, `gPrimeOrbit`, `IsNTuple`, `IsNTildeTuple`,
  `tupleStartIndex`, `IsInfBranch`, `IsNTildeTuple.exists_tendsto_isNTuple`
- `tableIdx`, `tableIdx_mono`, `cMap`, `bScaleL`, `bMap`, `IsCombinatorialMap`,
  `isCombinatorialMap_bMap`, `exists_combinatorialMap`

## Source correspondence

- Section 1 (`arXiv:2405.11148v1`, L262–264): `secondCountable_latticeIsometry_c0`,
  `exists_countable_dense_subgroup`.
- `\label{l:equivalences}` (L564–576): `tupleAct`, `orbitClosure`,
  `mem_orbitClosure_iff_orbitClosure_eq`.
- `\label{l:dense}` (L578–588): `noIsolatedPoints_of_orbit_nowhereDense`, `ptOrbitClosure`,
  `exists_dense_seq_disjoint_orbitClosure`.
- `\label{s:combinatorial}` (L593–643): `gPrimeOrbit`, `IsNTuple`, `IsNTildeTuple`, `tupleSlice`,
  `tupleStartIndex`, `IsInfBranch`, `prefixTuple`, `IsNTildeTuple.exists_tendsto_isNTuple`.
- `\label{l:bmap}` (L649–728): `tableIdx`, `tableIdx_mono`, `cMap`, `bScaleL`, `bMap`,
  `IsCombinatorialMap`, `exists_combinatorialMap`, `orbitBMap`, `IsOrbitCombinatorialMap`,
  `exists_orbitCombinatorialMap`.

## Formalization Notes

- In `\label{l:bmap}` (1) (`arXiv:2405.11148v1`, L653), the printed item writes
  `b(t) = b(s) ↔ g t = s` for `g ∈ G`, whereas the proof (L712) and all Section 4 quotient/dual
  arguments partition tuples by `[t] = [s]` (`orbitClosure G`). Both versions are formalized here:
  `IsCombinatorialMap` / `exists_combinatorialMap` encode `orbitClosure G s = orbitClosure G t`
  for Section 4, `IsOrbitCombinatorialMap` / `exists_orbitCombinatorialMap` prove the literal
  `G`-orbit statement standalone, and `CombinatorialErrata.lean`
  (`README.md#formalization-notes` #4) proves on a
  locally compact Polish metric space that no map can simultaneously satisfy literal item (1) and
  orbit-closure invariance `[t] = [s] → b(t) = b(s)`.
- In the remark after `\label{l:bmap}` (`arXiv:2405.11148v1`, L727), `j ≤ i` uses an undefined `j`
  instead of `p`; `tableIdx_mono` states `q ≤ n → p ≤ i → tableIdx p q ≤ tableIdx i n`.
-/

public section

namespace Papers.arxiv_2405_11148

open Filter Metric TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty ZeroAtInftyContinuousMap

/-! ### 1. Tuple slices, prefixes, action, and orbit-closure equivalence -/

section TupleSlice

/-- Contiguous slice `t|_a^b : Fin (b - a + 1) → X` of `t : Fin (n + 1) → X` for `a ≤ b ≤ n`. -/
@[expose] def tupleSlice {X : Type*} {n : ℕ} (t : Fin (n + 1) → X) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ n) : Fin (b - a + 1) → X := fun k ↦ t ⟨a + k.1, by omega⟩
theorem tupleSlice_def {X : Type*} {n : ℕ} (t : Fin (n + 1) → X) (a b : ℕ) (hab : a ≤ b)
    (hb : b ≤ n) : tupleSlice t a b hab hb = fun k ↦ t ⟨a + k.1, by omega⟩ := rfl
@[simp, grind =] theorem tupleSlice_apply {X : Type*} {n : ℕ} (t : Fin (n + 1) → X) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ n) (k : Fin (b - a + 1)) :
    tupleSlice t a b hab hb k = t ⟨a + k.1, by omega⟩ := rfl
@[simp] theorem tupleSlice_zero_self {X : Type*} {n : ℕ} (t : Fin (n + 1) → X) :
    tupleSlice t 0 n (Nat.zero_le n) le_rfl = t := by ext k; simp

/-- Finite prefix `τ|^m : Fin (m + 1) → X` of an infinite sequence `τ : ℕ → X`. -/
@[expose] def prefixTuple {X : Type*} (τ : ℕ → X) (m : ℕ) : Fin (m + 1) → X := fun k ↦ τ k.1
theorem prefixTuple_def {X : Type*} (τ : ℕ → X) (m : ℕ) :
    prefixTuple τ m = fun k ↦ τ k.1 := rfl
@[simp, grind =] theorem prefixTuple_apply {X : Type*} (τ : ℕ → X) (m : ℕ) (k : Fin (m + 1)) :
    prefixTuple τ m k = τ k.1 := rfl
@[simp] theorem tupleSlice_prefixTuple_succ {X : Type*} (τ : ℕ → X) (m : ℕ) :
    tupleSlice (prefixTuple τ (m + 1)) 0 m (Nat.zero_le m) (Nat.le_succ m) = prefixTuple τ m := by
  ext k; simp

end TupleSlice

section TupleActionLCT2

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Contravariant action of `T : LatticeIsometry C₀(X, ℝ)` on finite `n`-tuples `Fin n → X` by
coordinatewise evaluation of `T.latticeHomeomorph`. -/
@[expose] noncomputable def tupleAct (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ} (t : Fin n → X) :
    Fin n → X := fun i ↦ T.latticeHomeomorph (t i)
theorem tupleAct_def (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ} (t : Fin n → X) :
    tupleAct T t = fun i ↦ T.latticeHomeomorph (t i) := rfl
@[simp, grind =] theorem tupleAct_apply (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ} (t : Fin n → X)
    (i : Fin n) : tupleAct T t i = T.latticeHomeomorph (t i) := rfl
@[simp, grind =] theorem tupleAct_one {n : ℕ} (t : Fin n → X) :
    tupleAct (1 : LatticeIsometry C₀(X, ℝ)) t = t := by ext i; simp
@[simp, grind =] theorem tupleAct_mul (S T : LatticeIsometry C₀(X, ℝ)) {n : ℕ} (t : Fin n → X) :
    tupleAct (S * T) t = tupleAct T (tupleAct S t) := by ext i; simp
@[simp, grind =] theorem tupleAct_inv_apply (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ}
    (t : Fin n → X) : tupleAct T⁻¹ (tupleAct T t) = t := by ext i; simp
@[simp, grind =] theorem tupleAct_apply_inv (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ}
    (t : Fin n → X) : tupleAct T (tupleAct T⁻¹ t) = t := by ext i; simp

/-- `tupleAct T` is injective on `Fin n → X`. -/
theorem tupleAct_injective (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ} :
    Function.Injective (fun t : Fin n → X ↦ tupleAct T t) := fun _ _ h ↦ by
  simpa using congrArg (tupleAct T⁻¹) h

/-- `tupleAct T` is continuous on `Fin n → X` for every `T : LatticeIsometry C₀(X, ℝ)`. -/
theorem continuous_tupleAct (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ} :
    Continuous (fun t : Fin n → X ↦ tupleAct T t) :=
  continuous_pi fun i ↦ T.latticeHomeomorph.continuous.comp (continuous_apply i)

@[simp, grind =] theorem tupleAct_tupleSlice (T : LatticeIsometry C₀(X, ℝ)) {n : ℕ}
    (t : Fin (n + 1) → X) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    tupleAct T (tupleSlice t a b hab hb) = tupleSlice (tupleAct T t) a b hab hb := by ext k; simp

/-- Closure `[t]` of the `G`-orbit of `t : Fin n → X`. -/
@[expose] noncomputable def orbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ}
    (t : Fin n → X) : Set (Fin n → X) := closure (Set.range fun g : G ↦ tupleAct g.1 t)
theorem orbitClosure_def (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ} (t : Fin n → X) :
    orbitClosure G t = closure (Set.range fun g : G ↦ tupleAct g.1 t) := rfl
theorem isClosed_orbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ} (t : Fin n → X) :
    IsClosed (orbitClosure G t) := isClosed_closure
theorem tupleAct_mem_orbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ}
    (t : Fin n → X) (g : G) : tupleAct g.1 t ∈ orbitClosure G t := subset_closure ⟨g, rfl⟩
theorem self_mem_orbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ} (t : Fin n → X) :
    t ∈ orbitClosure G t := by simpa using tupleAct_mem_orbitClosure G t 1
theorem nonempty_orbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ} (t : Fin n → X) :
    (orbitClosure G t).Nonempty := ⟨t, self_mem_orbitClosure G t⟩

theorem tupleAct_mem_orbitClosure_of_mem (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ}
    {s t : Fin n → X} (hs : s ∈ orbitClosure G t) (g : G) :
    tupleAct g.1 s ∈ orbitClosure G t := by
  refine (closure_mono ?_)
    (image_closure_subset_closure_image (continuous_tupleAct g.1) ⟨s, hs, rfl⟩)
  rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h * g, by simp⟩
theorem orbitClosure_subset_of_mem (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ}
    {s t : Fin n → X} (hs : s ∈ orbitClosure G t) : orbitClosure G s ⊆ orbitClosure G t :=
  closure_minimal (by rintro _ ⟨g, rfl⟩; exact tupleAct_mem_orbitClosure_of_mem G hs g)
    (isClosed_orbitClosure G t)

/-- Acting on a tuple by an element of `G` preserves its orbit closure. -/
theorem orbitClosure_tupleAct (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {n : ℕ} (t : Fin n → X)
    (g : G) : orbitClosure G (tupleAct g.1 t) = orbitClosure G t :=
  le_antisymm (orbitClosure_subset_of_mem G (tupleAct_mem_orbitClosure G t g))
    (orbitClosure_subset_of_mem G (by simpa using tupleAct_mem_orbitClosure G (tupleAct g.1 t) g⁻¹))
theorem tupleSlice_mem_orbitClosure {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {n : ℕ}
    {s t : Fin (n + 1) → X} (hs : s ∈ orbitClosure G t) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    tupleSlice s a b hab hb ∈ orbitClosure G (tupleSlice t a b hab hb) := by
  have hcont : Continuous (fun u : Fin (n + 1) → X ↦ tupleSlice u a b hab hb) :=
    continuous_pi fun k ↦ continuous_apply (⟨a + k.1, by omega⟩ : Fin (n + 1))
  refine (closure_mono ?_) (image_closure_subset_closure_image hcont ⟨s, hs, rfl⟩)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, (tupleAct_tupleSlice g.1 t a b hab hb).symm⟩

/-- Orbit-closure equality on tuples passes to every contiguous slice. -/
theorem orbitClosure_tupleSlice_eq {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {n : ℕ}
    {s t : Fin (n + 1) → X} (hst : orbitClosure G s = orbitClosure G t) (a b : ℕ)
    (hab : a ≤ b) (hb : b ≤ n) :
    orbitClosure G (tupleSlice s a b hab hb) = orbitClosure G (tupleSlice t a b hab hb) :=
  le_antisymm (orbitClosure_subset_of_mem G (tupleSlice_mem_orbitClosure
      (hst ▸ self_mem_orbitClosure G s) a b hab hb))
    (orbitClosure_subset_of_mem G (tupleSlice_mem_orbitClosure
      (hst.symm ▸ self_mem_orbitClosure G t) a b hab hb))

end TupleActionLCT2

section TupleActionMetric

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

omit [LocallyCompactSpace X] in
private lemma isLocallyEquicontinuous_tupleFamily {ι : Type*} {φ : ι → X → X}
    (hφ : IsLocallyEquicontinuous φ) (n : ℕ) :
    IsLocallyEquicontinuous (fun i (t : Fin n → X) k ↦ φ i (t k)) := by
  rw [isLocallyEquicontinuous_iff_metric] at hφ ⊢; intro K hK ε hε
  obtain ⟨δ, hδ, hbound⟩ := hφ (⋃ i : Fin n, (fun t : Fin n → X ↦ t i) '' K)
    (isCompact_iUnion fun i ↦ hK.image (continuous_apply i)) ε hε
  refine ⟨δ, hδ, fun s hs t ht hst i ↦ (dist_pi_lt_iff hε).mpr fun k ↦ hbound (s k)
    (Set.mem_iUnion.mpr ⟨k, s, hs, rfl⟩) (t k) (Set.mem_iUnion.mpr ⟨k, t, ht, rfl⟩)
    ((dist_pi_lt_iff hδ).mp hst k) i⟩

/-- Local equicontinuity of `g ↦ g.1.latticeHomeomorph` on `X` lifts to `tupleAct` on
`Fin n → X`. -/
theorem isLocallyEquicontinuous_tupleAct {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) (n : ℕ) :
    IsLocallyEquicontinuous
      (fun g : G ↦ (tupleAct (g : LatticeIsometry C₀(X, ℝ)) : (Fin n → X) → (Fin n → X))) :=
  isLocallyEquicontinuous_tupleFamily hG n

/-- Equivalence characterization for tuple orbit closures: under local equicontinuity on a
locally compact metric space, `s ∈ orbitClosure G t` iff `orbitClosure G s = orbitClosure G t`. -/
theorem mem_orbitClosure_iff_orbitClosure_eq {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {n : ℕ} {s t : Fin n → X} : s ∈ orbitClosure G t ↔ orbitClosure G s = orbitClosure G t := by
  refine ⟨fun hst ↦ le_antisymm (orbitClosure_subset_of_mem G hst)
    (orbitClosure_subset_of_mem G ?_), fun h ↦ h ▸ self_mem_orbitClosure G s⟩
  have heq : Equicontinuous (fun g : G ↦ (tupleAct (g⁻¹ : G).1 : (Fin n → X) → (Fin n → X))) := by
    have h1 := isLocallyEquicontinuous_tupleFamily (isLocallyEquicontinuous_symm_of_subgroup hG) n
    have hfun : (fun g : G ↦ (tupleAct (g⁻¹ : G).1 : (Fin n → X) → (Fin n → X))) =
        fun (g : G) (u : Fin n → X) k ↦
          (g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph.symm (u k) := by
      ext g u k; simp [tupleAct_apply]
    exact hfun ▸ isLocallyEquicontinuous_iff_equicontinuous.mp h1
  rw [orbitClosure_def, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp ((heq s) {p | dist p.1 p.2 < ε} (Metric.dist_mem_uniformity hε))
  obtain ⟨_, ⟨g, rfl⟩, hgs⟩ := Metric.mem_closure_iff.mp hst δ hδ
  refine ⟨tupleAct (g⁻¹).1 s, ⟨g⁻¹, rfl⟩, ?_⟩
  have hstep : dist (tupleAct (g⁻¹).1 s) (tupleAct (g⁻¹).1 (tupleAct g.1 t)) < ε :=
    hball (by simpa [Metric.mem_ball, dist_comm] using hgs : tupleAct g.1 t ∈ Metric.ball s δ) g
  rwa [Subgroup.coe_inv, tupleAct_inv_apply, dist_comm] at hstep

/-- Symmetry of membership in tuple orbit closures under local equicontinuity. -/
theorem mem_orbitClosure_symm {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {n : ℕ} {s t : Fin n → X} : s ∈ orbitClosure G t ↔ t ∈ orbitClosure G s := by
  rw [mem_orbitClosure_iff_orbitClosure_eq hG, mem_orbitClosure_iff_orbitClosure_eq hG, eq_comm]

/-- Tuple orbit closures of inequivalent tuples are disjoint under local equicontinuity. -/
theorem disjoint_orbitClosure_of_notMem {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {n : ℕ} {s t : Fin n → X} (h : s ∉ orbitClosure G t) :
    Disjoint (orbitClosure G s) (orbitClosure G t) := by
  rw [Set.disjoint_left]; intro u hus hut
  exact h (((mem_orbitClosure_iff_orbitClosure_eq hG).mp hus |>.symm.trans
    ((mem_orbitClosure_iff_orbitClosure_eq hG).mp hut)) ▸ self_mem_orbitClosure G s)

end TupleActionMetric

/-! ### 2. Nowhere-dense orbits and dense orbit-disjoint sequence -/

section DenseSequenceLCT2

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- Closure `[x]` of the `G`-orbit of a single point `x : X`. -/
@[expose] noncomputable def ptOrbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (x : X) :
    Set X := closure (Set.range fun g : G ↦ g.1.latticeHomeomorph x)
theorem ptOrbitClosure_def (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (x : X) :
    ptOrbitClosure G x = closure (Set.range fun g : G ↦ g.1.latticeHomeomorph x) := rfl
theorem isClosed_ptOrbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (x : X) :
    IsClosed (ptOrbitClosure G x) := isClosed_closure
theorem self_mem_ptOrbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (x : X) :
    x ∈ ptOrbitClosure G x := subset_closure ⟨1, by simp⟩
theorem latticeHomeomorph_mem_ptOrbitClosure (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (x : X)
    (g : G) : g.1.latticeHomeomorph x ∈ ptOrbitClosure G x := subset_closure ⟨g, rfl⟩

theorem mem_ptOrbitClosure_iff_fin1 (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (x y : X) :
    y ∈ ptOrbitClosure G x ↔ (fun _ : Fin 1 ↦ y) ∈ orbitClosure G (fun _ : Fin 1 ↦ x) := by
  let e : X ≃ₜ (Fin 1 → X) := (Homeomorph.funUnique (Fin 1) X).symm
  have he : e '' (Set.range fun g : G ↦ g.1.latticeHomeomorph x) =
      Set.range fun g : G ↦ tupleAct g.1 (fun _ : Fin 1 ↦ x) := by
    ext u; simp only [Set.mem_image, Set.mem_range]; constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, by ext; rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, by ext; rfl⟩
  rw [ptOrbitClosure_def, orbitClosure_def, ← he, ← e.image_closure]
  exact (e.injective.mem_set_image).symm
theorem coord_mem_ptOrbitClosure {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {n : ℕ}
    {s t : Fin n → X} (hs : s ∈ orbitClosure G t) (k : Fin n) : s k ∈ ptOrbitClosure G (t k) := by
  refine (closure_mono ?_) (image_closure_subset_closure_image (continuous_apply k) ⟨s, hs, rfl⟩)
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩

/-- No singleton `{x}` is open when every `G`-orbit on `X` is nowhere dense. -/
theorem not_isOpen_singleton_of_orbit_nowhereDense (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) (x : X) :
    ¬ IsOpen ({x} : Set X) := fun hx_open ↦ by
  have hx_int : x ∈ interior (ptOrbitClosure G x) := mem_interior.mpr
    ⟨{x}, Set.singleton_subset_iff.mpr (self_mem_ptOrbitClosure G x), hx_open, Set.mem_singleton x⟩
  have h_empty : interior (ptOrbitClosure G x) = ∅ := hnd x
  rw [h_empty] at hx_int; exact hx_int

/-- If every `G`-orbit on `X` is nowhere dense, then `X` has no isolated points
(`PerfectSpace X`). -/
theorem noIsolatedPoints_of_orbit_nowhereDense (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) :
    PerfectSpace X := by
  rw [perfectSpace_iff_forall_not_isolated]; intro x; rw [Filter.neBot_iff]; intro hbot
  rw [← Filter.empty_mem_iff_bot, nhdsWithin, Filter.mem_inf_principal] at hbot
  have hx_nhds : ({x} : Set X) ∈ 𝓝 x :=
    Filter.mem_of_superset hbot fun _ hz ↦ by by_contra hne; exact hz hne
  exact not_isOpen_singleton_of_orbit_nowhereDense G hnd x
    (isOpen_iff_mem_nhds.mpr fun _ hy ↦ by cases hy; exact hx_nhds)

/-- Membership in `ptOrbitClosure G (t₀ j)` along a pairwise orbit-disjoint sequence `t₀` holds
if and only if the indices coincide. -/
theorem mem_ptOrbitClosure_denseSeq_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {t₀ : ℕ → X}
    (hdisj : Pairwise fun i j ↦ Disjoint (ptOrbitClosure G (t₀ i)) (ptOrbitClosure G (t₀ j)))
    {i j : ℕ} : t₀ i ∈ ptOrbitClosure G (t₀ j) ↔ i = j := by
  refine ⟨fun hmem ↦ ?_, fun h ↦ h ▸ self_mem_ptOrbitClosure G (t₀ i)⟩
  by_contra hij; exact (Set.disjoint_left.mp (hdisj hij)) (self_mem_ptOrbitClosure G (t₀ i)) hmem

end DenseSequenceLCT2

section DenseSequenceMetric

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

/-- Point orbit-closure equivalence characterization on `X`. -/
theorem ptOrbitClosure_eq_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) {x y : X} :
    y ∈ ptOrbitClosure G x ↔ ptOrbitClosure G y = ptOrbitClosure G x := by
  refine ⟨fun hyx ↦ ?_, fun h ↦ h ▸ self_mem_ptOrbitClosure G y⟩
  have h1 := (mem_orbitClosure_iff_orbitClosure_eq hG).mp
    ((mem_ptOrbitClosure_iff_fin1 G x y).mp hyx)
  ext z; rw [mem_ptOrbitClosure_iff_fin1, mem_ptOrbitClosure_iff_fin1, h1]

/-- Point orbit closures of inequivalent points are disjoint under local equicontinuity. -/
theorem disjoint_ptOrbitClosure_of_notMem {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {x y : X} (h : y ∉ ptOrbitClosure G x) :
    Disjoint (ptOrbitClosure G y) (ptOrbitClosure G x) := by
  rw [Set.disjoint_left]; intro z hzy hzx
  exact h (((ptOrbitClosure_eq_iff hG).mp hzy).symm.trans
    ((ptOrbitClosure_eq_iff hG).mp hzx) ▸ self_mem_ptOrbitClosure G y)

/-- Orbit-closure equality on tuples implies point orbit-closure equality in every coordinate. -/
theorem ptOrbitClosure_coord_eq {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {n : ℕ} {s t : Fin n → X} (hst : orbitClosure G s = orbitClosure G t) (k : Fin n) :
    ptOrbitClosure G (s k) = ptOrbitClosure G (t k) :=
  (ptOrbitClosure_eq_iff hG).mp (coord_mem_ptOrbitClosure (hst ▸ self_mem_orbitClosure G s) k)

omit [LocallyCompactSpace X] in
private lemma denseRange_tail_mem [PerfectSpace X] {s : ℕ → X}
    (hs : DenseRange s) (x : X) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ k ≥ N, dist x (s k) < ε := by
  let S : Set X := s '' {k : ℕ | k < N}
  have hS_fin : S.Finite := (Set.finite_lt_nat N).image s
  have hS_int : interior S = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro y hy
    have hy_open : IsOpen ({y} : Set X) := by
      have heq : ({y} : Set X) = interior S \ (S \ {y}) := by
        ext z; simp only [Set.mem_singleton_iff, Set.mem_sdiff]; constructor
        · rintro rfl; exact ⟨hy, fun h ↦ h.2 rfl⟩
        · rintro ⟨hz1, hz2⟩; by_contra hne; exact hz2 ⟨interior_subset hz1, hne⟩
      exact heq ▸ isOpen_interior.sdiff (hS_fin.subset Set.sdiff_subset).isClosed
    have hempty : (∅ : Set X) ∈ 𝓝[≠] y := by
      rw [nhdsWithin, Filter.mem_inf_principal]
      exact Filter.mem_of_superset (hy_open.mem_nhds (Set.mem_singleton y)) fun _ hz hne' ↦ hne' hz
    exact absurd (Filter.empty_mem_iff_bot.mp hempty) (PerfectSpace.not_isolated y).ne
  obtain ⟨z, hz_ball, hz_notS⟩ := (interior_eq_empty_iff_dense_compl.mp hS_int).inter_open_nonempty
    (Metric.ball x ε) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hε⟩
  obtain ⟨k, hk⟩ := hs.exists_mem_open
    (Metric.isOpen_ball.inter hS_fin.isClosed.isOpen_compl) ⟨z, hz_ball, hz_notS⟩
  exact ⟨k, by by_contra hlt; exact hk.2 ⟨k, not_le.mp hlt, rfl⟩,
    by simpa [Metric.mem_ball, dist_comm] using hk.1⟩

/-- Existence of a dense sequence `t₀ : ℕ → X` with pairwise disjoint point orbit closures. -/
theorem exists_dense_seq_disjoint_orbitClosure [PolishSpace X] [Nonempty X]
    (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ g.1.latticeHomeomorph x)) :
    ∃ t₀ : ℕ → X, DenseRange t₀ ∧
      Pairwise fun i j ↦ Disjoint (ptOrbitClosure G (t₀ i)) (ptOrbitClosure G (t₀ j)) := by
  have hperf : PerfectSpace X := noIsolatedPoints_of_orbit_nowhereDense G hnd
  obtain ⟨s, hs_dense⟩ := TopologicalSpace.exists_dense_seq X
  have hstep : ∀ (k : ℕ) (prev : ∀ i, i < k → X), ∃ x : X,
      dist (s k) x < (1 / 2 : ℝ) ^ k ∧ ∀ i (hi : i < k), x ∉ ptOrbitClosure G (prev i hi) := by
    intro k prev
    have hFc_dense : Dense (⋃ i : Fin k, ptOrbitClosure G (prev i.1 i.2))ᶜ :=
      (isClosed_isNowhereDense_iff_compl.mp
        ⟨isClosed_iUnion_of_finite fun _ ↦ isClosed_ptOrbitClosure G _,
          IsNowhereDense.iUnion fun _ ↦ (hnd _).closure⟩).2
    obtain ⟨x, hx_ball, hx_notF⟩ := hFc_dense.inter_open_nonempty
      (Metric.ball (s k) ((1 / 2 : ℝ) ^ k)) Metric.isOpen_ball
      ⟨s k, Metric.mem_ball_self (by positivity)⟩
    exact ⟨x, by simpa [Metric.mem_ball, dist_comm] using hx_ball,
      fun i hi hmem ↦ hx_notF (Set.mem_iUnion.mpr ⟨⟨i, hi⟩, hmem⟩)⟩
  let t₀ : ℕ → X := WellFounded.fix Nat.lt_wfRel.wf fun k prev ↦ (hstep k prev).choose
  have ht₀_spec : ∀ k, dist (s k) (t₀ k) < (1 / 2 : ℝ) ^ k ∧
      ∀ i < k, t₀ k ∉ ptOrbitClosure G (t₀ i) := fun k ↦ by
    rw [show t₀ k = (hstep k fun i _ ↦ t₀ i).choose from WellFounded.fix_eq _ _ k]
    exact (hstep k fun i _ ↦ t₀ i).choose_spec
  refine ⟨t₀, Metric.denseRange_iff.mpr fun x ε hε ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨k, hkN, hxk⟩ := denseRange_tail_mem hs_dense x (half_pos hε) N
    refine ⟨k, lt_of_le_of_lt (dist_triangle x (s k) (t₀ k)) ?_⟩
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hkN
    linarith [(ht₀_spec k).1]
  · rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
    · exact (disjoint_ptOrbitClosure_of_notMem hG ((ht₀_spec j).2 i hij_lt)).symm
    · exact absurd rfl hij
    · exact disjoint_ptOrbitClosure_of_notMem hG ((ht₀_spec i).2 j hji_lt)

end DenseSequenceMetric

/-! ### 3. SOT second-countability and countable dense subgroups -/

section Separability

variable {X : Type*}

/-- Under SOT, `LatticeIsometry C₀(X, ℝ)` is second-countable whenever `X` is a second-countable
locally compact metric space. -/
theorem secondCountable_latticeIsometry_c0 [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] :
    SecondCountableTopology (LatticeIsometry C₀(X, ℝ)) := inferInstance

private def evalWord {H : Type*} [Group H] (S : Set H) : List (S × Bool) → H
  | [] => 1
  | p :: l => (if p.2 then p.1.1 else p.1.1⁻¹) * evalWord S l
private lemma evalWord_append {H : Type*} [Group H] {S : Set H} (l₁ l₂ : List (S × Bool)) :
    evalWord S (l₁ ++ l₂) = evalWord S l₁ * evalWord S l₂ := by
  induction l₁ with | nil => simp [evalWord] | cons _ _ ih => simp [evalWord, ih, mul_assoc]
private lemma evalWord_inv {H : Type*} [Group H] {S : Set H} (l : List (S × Bool)) :
    evalWord S (l.reverse.map fun p ↦ (p.1, !p.2)) = (evalWord S l)⁻¹ := by
  induction l with
  | nil => simp [evalWord]
  | cons p l ih =>
    rcases p with ⟨x, b⟩
    rw [List.reverse_cons, List.map_append, evalWord_append, ih, List.map_singleton]
    cases b <;> simp [evalWord]

/-- Every subgroup `G ≤ LatticeIsometry C₀(X, ℝ)` admits a countable SOT-dense subgroup `G' ≤ G`
when `X` is a second-countable locally compact metric space. -/
theorem exists_countable_dense_subgroup [MetricSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) :
    ∃ G' : Subgroup G, Countable G' ∧ Dense (G' : Set G) := by
  have : SecondCountableTopology (LatticeIsometry C₀(X, ℝ)) := secondCountable_latticeIsometry_c0
  have : SecondCountableTopology G := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨S, hS_count, hS_dense⟩ := TopologicalSpace.exists_countable_dense G
  refine ⟨Subgroup.closure S, ?_, hS_dense.mono Subgroup.subset_closure⟩
  have hsub : (Subgroup.closure S : Set G) ⊆ Set.range (evalWord S) := by
    intro g hg; induction hg using Subgroup.closure_induction with
    | mem x hx => exact ⟨[(⟨x, hx⟩, true)], by simp [evalWord]⟩
    | one => exact ⟨[], rfl⟩
    | mul _ _ _ _ ihx ihy =>
      obtain ⟨l₁, rfl⟩ := ihx; obtain ⟨l₂, rfl⟩ := ihy; exact ⟨l₁ ++ l₂, evalWord_append l₁ l₂⟩
    | inv _ _ ihx =>
      obtain ⟨l, rfl⟩ := ihx; exact ⟨l.reverse.map fun p ↦ (p.1, !p.2), evalWord_inv l⟩
  have : Countable S := hS_count.to_subtype
  exact ((Set.countable_range (evalWord S)).mono hsub).to_subtype

/-- For every `x : X`, the point map `T ↦ T.latticeHomeomorph x` is SOT-continuous on
`LatticeIsometry C₀(X, ℝ)`. -/
theorem continuous_latticeHomeomorph_eval [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (x : X) : Continuous (fun T : LatticeIsometry C₀(X, ℝ) ↦ T.latticeHomeomorph x) := by
  rw [continuous_iff_continuousAt]; intro T₀; rw [ContinuousAt, _root_.tendsto_nhds]
  intro U hU_open hxU
  obtain ⟨u, hux, hu_zero, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one_of_isOpen hU_open hxU
  filter_upwards [(continuous_eval_const u).continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (T₀ u) (by norm_num : (0 : ℝ) < 1 / 2))] with T hT
  have hnorm : ‖T u - T₀ u‖ < 1 / 2 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hT
  have hdiff : |T u x - T₀ u x| ≤ ‖T u - T₀ u‖ := by
    simpa only [sub_apply, Real.norm_eq_abs] using
      ZeroAtInftyContinuousMap.norm_coe_le_norm (T u - T₀ u) x
  have hT₀u : T₀ u x = 1 := by rw [T₀.apply_eq_comp_latticeHomeomorph u x, hux]
  have hTu : T u x = u (T.latticeHomeomorph x) := T.apply_eq_comp_latticeHomeomorph u x
  by_contra hnot; rw [hTu, hu_zero _ hnot, hT₀u] at hdiff; norm_num at hdiff; linarith

end Separability

/-! ### 4. Tuple sets `N`, `\widetilde{N}`, branches `[[N]]`, and `NTilde` density -/

section TupleClassesLCT2

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]

/-- The `G'`-orbit of `x : X` under a subgroup `G' ≤ G` of `LatticeIsometry C₀(X, ℝ)`. -/
@[expose] noncomputable def gPrimeOrbit {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (G' : Subgroup G) (x : X) : Set X :=
  Set.range fun g : G' ↦ (g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x
theorem gPrimeOrbit_def {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (x : X) :
    gPrimeOrbit G' x =
      Set.range fun g : G' ↦ (g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x := rfl
@[simp, grind =] theorem mem_gPrimeOrbit_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (G' : Subgroup G) (x y : X) :
    y ∈ gPrimeOrbit G' x ↔ ∃ g : G', (g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph x = y :=
  Iff.rfl
theorem self_mem_gPrimeOrbit {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (G' : Subgroup G) (x : X) : x ∈ gPrimeOrbit G' x := ⟨1, by simp⟩
theorem latticeHomeomorph_mem_gPrimeOrbit {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {x y : X} (hy : y ∈ gPrimeOrbit G' x) (g : G') :
    (g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph y ∈ gPrimeOrbit G' x := by
  obtain ⟨h, rfl⟩ := hy; exact ⟨h * g, by simp⟩
theorem gPrimeOrbit_subset_ptOrbitClosure {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (G' : Subgroup G) (x : X) : gPrimeOrbit G' x ⊆ ptOrbitClosure G x := by
  rintro _ ⟨g, rfl⟩; exact latticeHomeomorph_mem_ptOrbitClosure G x (g : G)
theorem countable_gPrimeOrbit {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    (hG' : Countable G') (x : X) : (gPrimeOrbit G' x).Countable := by
  have : Countable G' := hG'; exact Set.countable_range _

/-- When `G'` is SOT-dense in `G`, `closure (gPrimeOrbit G' x) = ptOrbitClosure G x`. -/
theorem closure_gPrimeOrbit_eq {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    (hG' : Dense (G' : Set G)) (x : X) : closure (gPrimeOrbit G' x) = ptOrbitClosure G x := by
  refine le_antisymm (closure_minimal (gPrimeOrbit_subset_ptOrbitClosure G' x)
    (isClosed_ptOrbitClosure G x)) (closure_minimal ?_ isClosed_closure)
  rintro _ ⟨g, rfl⟩
  refine (closure_mono (by rintro _ ⟨h, hh, rfl⟩; exact ⟨⟨h, hh⟩, rfl⟩))
    (image_closure_subset_closure_image
      ((continuous_latticeHomeomorph_eval x).comp continuous_subtype_val) ⟨g, hG' g, rfl⟩)

/-- Contiguous `G'`-orbit tuple predicate `t ∈ N` starting at index `i` of length `n + 1 ≥ 2`. -/
@[expose] def IsNTuple {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (t₀ : ℕ → X)
    (i n : ℕ) (t : Fin (n + 1) → X) : Prop :=
  1 ≤ n ∧ ∀ k : Fin (n + 1), t k ∈ gPrimeOrbit G' (t₀ (i + k.1))
theorem isNTuple_def {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (t₀ : ℕ → X)
    (i n : ℕ) (t : Fin (n + 1) → X) : IsNTuple G' t₀ i n t =
      (1 ≤ n ∧ ∀ k : Fin (n + 1), t k ∈ gPrimeOrbit G' (t₀ (i + k.1))) := rfl
@[simp, grind =] theorem isNTuple_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G)
    (t₀ : ℕ → X) (i n : ℕ) (t : Fin (n + 1) → X) : IsNTuple G' t₀ i n t ↔
      1 ≤ n ∧ ∀ k : Fin (n + 1), t k ∈ gPrimeOrbit G' (t₀ (i + k.1)) := Iff.rfl

/-- Contiguous orbit-closure tuple predicate `t ∈ \widetilde{N}` of length `n + 1 ≥ 2`. -/
@[expose] def IsNTildeTuple (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (t₀ : ℕ → X) (i n : ℕ)
    (t : Fin (n + 1) → X) : Prop :=
  1 ≤ n ∧ ∀ k : Fin (n + 1), t k ∈ ptOrbitClosure G (t₀ (i + k.1))
theorem isNTildeTuple_def (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (t₀ : ℕ → X) (i n : ℕ)
    (t : Fin (n + 1) → X) : IsNTildeTuple G t₀ i n t =
      (1 ≤ n ∧ ∀ k : Fin (n + 1), t k ∈ ptOrbitClosure G (t₀ (i + k.1))) := rfl
@[simp, grind =] theorem isNTildeTuple_iff (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (t₀ : ℕ → X)
    (i n : ℕ) (t : Fin (n + 1) → X) : IsNTildeTuple G t₀ i n t ↔
      1 ≤ n ∧ ∀ k : Fin (n + 1), t k ∈ ptOrbitClosure G (t₀ (i + k.1)) := Iff.rfl
theorem IsNTuple.isNTildeTuple {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) :
    IsNTildeTuple G t₀ i n t :=
  ⟨ht.1, fun k ↦ gPrimeOrbit_subset_ptOrbitClosure G' (t₀ (i + k.1)) (ht.2 k)⟩
theorem IsNTuple.slice {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) {a b : ℕ}
    (hab : a < b) (hb : b ≤ n) : IsNTuple G' t₀ (i + a) (b - a) (tupleSlice t a b hab.le hb) :=
  ⟨by omega, fun k ↦ by simpa [tupleSlice_apply, add_assoc] using ht.2 ⟨a + k.1, by omega⟩⟩
theorem IsNTildeTuple.slice {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {t₀ : ℕ → X} {i n : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTildeTuple G t₀ i n t) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    IsNTildeTuple G t₀ (i + a) (b - a) (tupleSlice t a b hab.le hb) :=
  ⟨by omega, fun k ↦ by simpa [tupleSlice_apply, add_assoc] using ht.2 ⟨a + k.1, by omega⟩⟩
theorem IsNTuple.tupleAct {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) (g : G') :
    IsNTuple G' t₀ i n (tupleAct (g : LatticeIsometry C₀(X, ℝ)) t) :=
  ⟨ht.1, fun k ↦ latticeHomeomorph_mem_gPrimeOrbit (ht.2 k) g⟩

/-- Uniqueness of starting index `i` for `IsNTildeTuple` under disjoint orbit closures. -/
theorem IsNTildeTuple.unique_index {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {t₀ : ℕ → X}
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i₁ i₂ n : ℕ} {t : Fin (n + 1) → X}
    (ht₁ : IsNTildeTuple G t₀ i₁ n t) (ht₂ : IsNTildeTuple G t₀ i₂ n t) : i₁ = i₂ := by
  by_contra hne
  exact (Set.disjoint_left.mp (hdisj hne)) (by simpa using ht₁.2 0) (by simpa using ht₂.2 0)
/-- Uniqueness of starting index `i` for `IsNTuple` under disjoint orbit closures. -/
theorem IsNTuple.unique_index {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X}
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i₁ i₂ n : ℕ} {t : Fin (n + 1) → X}
    (ht₁ : IsNTuple G' t₀ i₁ n t) (ht₂ : IsNTuple G' t₀ i₂ n t) : i₁ = i₂ :=
  ht₁.isNTildeTuple.unique_index hdisj ht₂.isNTildeTuple

/-- Recover the unique starting index `i` on `IsNTildeTuple` (or `0` otherwise). -/
@[expose] noncomputable def tupleStartIndex (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (t₀ : ℕ → X)
    {n : ℕ} (t : Fin (n + 1) → X) : ℕ := by
  classical exact if h : ∃ i, IsNTildeTuple G t₀ i n t then h.choose else 0
theorem tupleStartIndex_def (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (t₀ : ℕ → X)
    {n : ℕ} (t : Fin (n + 1) → X) : tupleStartIndex G t₀ t =
      by classical exact if h : ∃ i, IsNTildeTuple G t₀ i n t then h.choose else 0 := rfl
/-- `tupleStartIndex G t₀ t` recovers `i` on `IsNTildeTuple G t₀ i n t`. -/
theorem tupleStartIndex_eq {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {t₀ : ℕ → X}
    (hdisj : Pairwise fun p q ↦ Disjoint (ptOrbitClosure G (t₀ p)) (ptOrbitClosure G (t₀ q)))
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTildeTuple G t₀ i n t) :
    tupleStartIndex G t₀ t = i := by
  classical rw [tupleStartIndex_def]; split_ifs with h
  · exact h.choose_spec.unique_index hdisj ht
  · exact absurd ⟨i, ht⟩ h

/-- Infinite branch predicate `τ ∈ [[N]]` starting at index `i`. -/
@[expose] def IsInfBranch {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (t₀ : ℕ → X)
    (i : ℕ) (τ : ℕ → X) : Prop := ∀ k : ℕ, τ k ∈ gPrimeOrbit G' (t₀ (i + k))
theorem isInfBranch_def {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G) (t₀ : ℕ → X)
    (i : ℕ) (τ : ℕ → X) :
    IsInfBranch G' t₀ i τ = (∀ k : ℕ, τ k ∈ gPrimeOrbit G' (t₀ (i + k))) := rfl
@[simp, grind =] theorem isInfBranch_iff {G : Subgroup (LatticeIsometry C₀(X, ℝ))} (G' : Subgroup G)
    (t₀ : ℕ → X) (i : ℕ) (τ : ℕ → X) :
    IsInfBranch G' t₀ i τ ↔ ∀ k : ℕ, τ k ∈ gPrimeOrbit G' (t₀ (i + k)) := Iff.rfl
theorem IsInfBranch.isNTuple_prefixTuple {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    {G' : Subgroup G} {t₀ : ℕ → X} {i : ℕ} {τ : ℕ → X} (hτ : IsInfBranch G' t₀ i τ)
    {m : ℕ} (hm : 1 ≤ m) : IsNTuple G' t₀ i m (prefixTuple τ m) := ⟨hm, fun k ↦ hτ k.1⟩

end TupleClassesLCT2

/-- Every tuple `s ∈ \widetilde{N}` is the limit of a sequence of tuples in `N` with the same
starting index `i` and length `n + 1`. -/
theorem IsNTildeTuple.exists_tendsto_isNTuple {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} (hG' : Dense (G' : Set G))
    {t₀ : ℕ → X} {i n : ℕ} {s : Fin (n + 1) → X} (hs : IsNTildeTuple G t₀ i n s) :
    ∃ sSeq : ℕ → Fin (n + 1) → X,
      (∀ m, IsNTuple G' t₀ i n (sSeq m)) ∧ Tendsto sSeq atTop (𝓝 s) := by
  have hex : ∀ (m : ℕ) (k : Fin (n + 1)),
      ∃ y ∈ gPrimeOrbit G' (t₀ (i + k.1)), dist y (s k) < 1 / ((m : ℝ) + 1) := fun m k ↦ by
    obtain ⟨y, hy, hdist⟩ := Metric.mem_closure_iff.mp ((closure_gPrimeOrbit_eq hG' _).symm ▸
      hs.2 k) (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨y, hy, by simpa [dist_comm] using hdist⟩
  refine ⟨fun m k ↦ (hex m k).choose, fun m ↦ ⟨hs.1, fun k ↦ (hex m k).choose_spec.1⟩, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
  refine ⟨M, fun m hm ↦ (dist_pi_lt_iff hε).mpr fun k ↦ lt_of_lt_of_le (hex m k).choose_spec.2
    ((by gcongr : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1)).trans hM.le)⟩

/-! ### 5. Triangular table index, maps `b` and `c`, and combinatorial property bundle -/

section TableAndBase

/-- 1-based triangular table index of the 0-based pair `(i, n)` corresponding to `(i + 1, ...,
i + n + 1)`. -/
@[expose] def tableIdx (i n : ℕ) : ℕ := (i + n - 1) * (i + n) / 2 + n
theorem tableIdx_def (i n : ℕ) : tableIdx i n = (i + n - 1) * (i + n) / 2 + n := rfl

private lemma tri_succ (r : ℕ) : (r - 1) * r / 2 + r = r * (r + 1) / 2 := by
  rcases r with _ | r
  · simp
  · rw [Nat.succ_sub_one, show (r + 1) * (r + 2) = r * (r + 1) + 2 * (r + 1) by ring,
      Nat.add_mul_div_left _ _ (by omega)]

theorem tableIdx_pos {i n : ℕ} (hn : 1 ≤ n) : 1 ≤ tableIdx i n := by rw [tableIdx_def]; omega
theorem tableIdx_ge_add {i n : ℕ} (hn : 1 ≤ n) : i + n ≤ tableIdx i n := by
  rw [tableIdx_def]; rcases i with _ | i
  · omega
  · have hmul : 2 * (i + n) ≤ (i + 1 + n - 1) * (i + 1 + n) := by
      rw [show i + 1 + n - 1 = i + n by omega, mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
theorem tableIdx_lt_succ_right (i n : ℕ) : tableIdx i n < tableIdx i (n + 1) := by
  rw [tableIdx_def, tableIdx_def]
  have := Nat.div_le_div_right (c := 2)
    (Nat.mul_le_mul (by omega : i + n - 1 ≤ i + (n + 1) - 1) (by omega : i + n ≤ i + (n + 1)))
  omega

/-- Injectivity of `tableIdx` on pairs `(i, n)` with `1 ≤ n`. -/
theorem tableIdx_eq_iff {i₁ i₂ n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    tableIdx i₁ n₁ = tableIdx i₂ n₂ ↔ (i₁, n₁) = (i₂, n₂) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by cases h; rfl⟩
  have hlt : ∀ {a₁ b₁ a₂ b₂ : ℕ}, 1 ≤ b₂ → a₁ + b₁ < a₂ + b₂ →
      tableIdx a₁ b₁ < tableIdx a₂ b₂ := fun {a₁ b₁ a₂ b₂} _ _ ↦ by
    have h1 : tableIdx a₁ b₁ ≤ (a₁ + b₁) * (a₁ + b₁ + 1) / 2 := by
      rw [tableIdx_def, ← tri_succ]; omega
    have h2 := Nat.div_le_div_right (c := 2)
      (Nat.mul_le_mul (by omega : a₁ + b₁ ≤ a₂ + b₂ - 1) (by omega : a₁ + b₁ + 1 ≤ a₂ + b₂))
    exact (h1.trans h2).trans_lt (by rw [tableIdx_def]; omega)
  rcases lt_trichotomy (i₁ + n₁) (i₂ + n₂) with h1 | hsum | h2
  · exact absurd heq (hlt hn₂ h1).ne
  · have hdiv : (i₁ + n₁ - 1) * (i₁ + n₁) / 2 = (i₂ + n₂ - 1) * (i₂ + n₂) / 2 := by rw [hsum]
    rw [tableIdx_def, tableIdx_def, hdiv] at heq; exact Prod.ext (by omega) (by omega)
  · exact absurd heq.symm (hlt hn₁ h2).ne

/-- Corrected table-index monotonicity: if `q ≤ n` and `p ≤ i`, then `tableIdx p q ≤ tableIdx i n`.
-/
theorem tableIdx_mono {p q i n : ℕ} (hqn : q ≤ n) (hpi : p ≤ i) : tableIdx p q ≤ tableIdx i n := by
  rw [tableIdx_def, tableIdx_def]
  have := Nat.div_le_div_right (c := 2)
    (Nat.mul_le_mul (by omega : p + q - 1 ≤ i + n - 1) (by omega : p + q ≤ i + n))
  omega

/-- Target integer multiple-of-3 exponent map `c(i, n) = 3 * tableIdx i n`. -/
@[expose] def cMap (i n : ℕ) : ℕ := 3 * tableIdx i n
theorem cMap_def (i n : ℕ) : cMap i n = 3 * tableIdx i n := rfl
theorem cMap_dvd_three (i n : ℕ) : 3 ∣ cMap i n := ⟨tableIdx i n, rfl⟩

/-- Injectivity of `cMap` on pairs `(i, n)` with `1 ≤ n`. -/
theorem cMap_eq_iff {i₁ i₂ n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    cMap i₁ n₁ = cMap i₂ n₂ ↔ (i₁, n₁) = (i₂, n₂) := by
  rw [cMap_def, cMap_def, Nat.mul_left_cancel_iff (by omega), tableIdx_eq_iff hn₁ hn₂]
theorem three_mul_add_le_cMap {i n : ℕ} (hn : 1 ≤ n) : 3 * (i + n) ≤ cMap i n :=
  Nat.mul_le_mul_left 3 (tableIdx_ge_add hn)
theorem cMap_add_three_le_succ (i n : ℕ) : cMap i n + 3 ≤ cMap i (n + 1) := by
  have hlt := tableIdx_lt_succ_right i n; rw [cMap_def, cMap_def]; omega

/-- Concrete integer base `L > 9` (cast to `ℝ`) satisfying `∑' n, L ^ (-(n + 1 : ℤ)) < C - lam 0`
whenever `lam 0 < C`. -/
@[expose] noncomputable def bScaleL (C : ℝ) (lam : ℕ → ℝ) : ℝ :=
  ((Nat.ceil (1 / (C - lam 0)) + 10 : ℕ) : ℝ)
theorem nine_lt_bScaleL (C : ℝ) (lam : ℕ → ℝ) : 9 < bScaleL C lam :=
  (by norm_num : (9 : ℝ) < ((10 : ℕ) : ℝ)).trans_le
    (Nat.cast_le.mpr (by omega : 10 ≤ Nat.ceil (1 / (C - lam 0)) + 10))
private lemma inv_zpow_succ_eq {L : ℝ} :
    (fun n : ℕ ↦ L ^ (-(n + 1 : ℤ))) = fun n : ℕ ↦ L⁻¹ * (L⁻¹) ^ n := by
  ext n; rw [show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    pow_succ', mul_inv_rev, inv_pow, mul_comm]
theorem summable_inv_pow_bScaleL (C : ℝ) (lam : ℕ → ℝ) :
    Summable (fun n : ℕ ↦ bScaleL C lam ^ (-(n + 1 : ℤ))) := by
  have hL : 1 < bScaleL C lam := lt_trans (by norm_num) (nine_lt_bScaleL C lam)
  rw [inv_zpow_succ_eq]
  exact (summable_geometric_of_lt_one (inv_nonneg.mpr (zero_lt_one.trans hL).le)
    (inv_lt_one_of_one_lt₀ hL)).mul_left _
theorem tsum_inv_pow_bScaleL_lt {C : ℝ} {lam : ℕ → ℝ} (hlam0 : lam 0 < C) :
    ∑' n : ℕ, bScaleL C lam ^ (-(n + 1 : ℤ)) < C - lam 0 := by
  have hL : 1 < bScaleL C lam := lt_trans (by norm_num) (nine_lt_bScaleL C lam)
  have hL0 : bScaleL C lam ≠ 0 := (zero_lt_one.trans hL).ne'
  have hL1 : bScaleL C lam - 1 ≠ 0 := sub_ne_zero.mpr hL.ne'
  rw [inv_zpow_succ_eq, tsum_mul_left, tsum_geometric_of_lt_one
    (inv_nonneg.mpr (zero_lt_one.trans hL).le) (inv_lt_one_of_one_lt₀ hL),
    show (bScaleL C lam)⁻¹ * (1 - (bScaleL C lam)⁻¹)⁻¹ = (bScaleL C lam - 1)⁻¹ by field_simp]
  have hceil : 1 / (C - lam 0) ≤ (Nat.ceil (1 / (C - lam 0)) : ℝ) := Nat.le_ceil _
  exact inv_lt_of_inv_lt₀ (sub_pos.mpr hlam0)
    (by unfold bScaleL; push_cast; rw [← one_div]; linarith)

end TableAndBase

section BMapConstruction

private lemma countable_isNTuple {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} (hG' : Countable G')
    (t₀ : ℕ → X) (i n : ℕ) : {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t}.Countable := by
  have : Countable G' := hG'
  refine (Set.countable_range fun (gs : Fin (n + 1) → G') (k : Fin (n + 1)) ↦
    (gs k : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph (t₀ (i + k.1))).mono fun _ ht ↦ ?_
  choose gs hgs using ht.2; exact ⟨gs, funext hgs⟩
private noncomputable def finClassEquiv {α : Type*} {𝒜 : Set α} (h𝒜_fin : 𝒜.Finite)
    (h𝒜_ne : 𝒜.Nonempty) : Fin ((h𝒜_fin.toFinset.card - 1) + 1) ≃ h𝒜_fin.toFinset := by
  have hpos : 1 ≤ h𝒜_fin.toFinset.card :=
    Finset.card_pos.mpr ⟨h𝒜_ne.some, h𝒜_fin.mem_toFinset.mpr h𝒜_ne.choose_spec⟩
  exact (finCongr (by omega : h𝒜_fin.toFinset.card - 1 + 1 = h𝒜_fin.toFinset.card)).trans
    (Finset.equivFin h𝒜_fin.toFinset).symm
private noncomputable def infClassEquiv {α : Type*} {𝒜 : Set α} (h𝒜_count : 𝒜.Countable)
    (h𝒜_inf : 𝒜.Infinite) : ℕ ≃ 𝒜 := by
  have : Countable 𝒜 := h𝒜_count.to_subtype; have : Infinite 𝒜 := h𝒜_inf.to_subtype
  exact Classical.choice inferInstance
private noncomputable def expFin (K cVal : ℕ) (k : Fin (K + 1)) : ℝ :=
  if K = 0 then (cVal : ℝ) else (cVal : ℝ) - ((K - k.1 : ℕ) : ℝ) / (K : ℝ)
private lemma expFin_strictMono (K cVal : ℕ) : StrictMono (expFin K cVal) := fun j k hjk ↦ by
  by_cases hK : K = 0
  · subst hK; rw [Fin.eq_zero j, Fin.eq_zero k] at hjk; exact absurd rfl hjk.ne
  · simp only [expFin, hK, ↓reduceIte, sub_lt_sub_iff_left]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (by omega))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))
private lemma expFin_mem_Icc (K cVal : ℕ) (k : Fin (K + 1)) :
    (cVal : ℝ) - 1 ≤ expFin K cVal k ∧ expFin K cVal k ≤ (cVal : ℝ) := by
  by_cases hK : K = 0
  · simp [expFin, hK]
  · simp only [expFin, hK, ↓reduceIte]
    have hle : ((K - k.1 : ℕ) : ℝ) / (K : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK))).mpr
        (Nat.cast_le.mpr (Nat.sub_le K k.1))
    have hnn : 0 ≤ ((K - k.1 : ℕ) : ℝ) / (K : ℝ) := by positivity
    exact ⟨by linarith, by linarith⟩
private lemma expFin_last (K cVal : ℕ) : expFin K cVal (Fin.last K) = (cVal : ℝ) := by
  by_cases hK : K = 0 <;> simp [expFin, hK]
private noncomputable def expInf (cVal k : ℕ) : ℝ := (cVal : ℝ) - 1 / ((k : ℝ) + 1)
private lemma expInf_strictMono (cVal : ℕ) : StrictMono (expInf cVal) := fun _ _ _ ↦ by
  simp only [expInf, sub_lt_sub_iff_left]; gcongr
private lemma expInf_mem_Ico (cVal k : ℕ) :
    (cVal : ℝ) - 1 ≤ expInf cVal k ∧ expInf cVal k < (cVal : ℝ) := by
  have hle : 1 / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
  simp only [expInf]; exact ⟨by linarith, by linarith⟩
private lemma expInf_tendsto (cVal : ℕ) : Tendsto (expInf cVal) atTop (𝓝 (cVal : ℝ)) := by
  have h : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  unfold expInf; simpa only [sub_zero] using (tendsto_const_nhds (x := (cVal : ℝ))).sub h

/-- Explicit construction of the combinatorial map `b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ`
encoding `orbitClosure G`-equivalence classes on `IsNTuple G' t₀ i n`. -/
noncomputable def bMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G) (t₀ : ℕ → X)
    (L : ℝ) (hG' : Countable G') {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) : ℝ := by
  classical
  exact if ht : IsNTuple G' t₀ i n t then
    let Classes : Set (Set (Fin (n + 1) → X)) := orbitClosure G '' {s | IsNTuple G' t₀ i n s}
    if hfin : Classes.Finite then
      L ^ expFin (hfin.toFinset.card - 1) (cMap i n)
        ((finClassEquiv hfin ⟨orbitClosure G t, t, ht, rfl⟩).symm
          ⟨orbitClosure G t, hfin.mem_toFinset.mpr ⟨t, ht, rfl⟩⟩)
    else
      let hcount : Classes.Countable := (countable_isNTuple hG' t₀ i n).image (orbitClosure G)
      L ^ expInf (cMap i n) ((infClassEquiv hcount hfin).symm ⟨orbitClosure G t, ⟨t, ht, rfl⟩⟩)
  else 0

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}

private lemma bMap_eq_fin {L : ℝ} {hG' : Countable G'} {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t)
    (hfin : (orbitClosure G '' {s : Fin (n + 1) → X | IsNTuple G' t₀ i n s}).Finite) :
    bMap G G' t₀ L hG' i t = L ^ expFin (hfin.toFinset.card - 1) (cMap i n)
      ((finClassEquiv hfin ⟨orbitClosure G t, t, ht, rfl⟩).symm
        ⟨orbitClosure G t, hfin.mem_toFinset.mpr ⟨t, ht, rfl⟩⟩) := by
  classical
  rw [bMap]; simp only [ht, ↓reduceDIte, hfin]

private lemma bMap_eq_inf {L : ℝ} {hG' : Countable G'} {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t)
    (hinf : (orbitClosure G '' {s : Fin (n + 1) → X | IsNTuple G' t₀ i n s}).Infinite) :
    bMap G G' t₀ L hG' i t = L ^ expInf (cMap i n)
      ((infClassEquiv ((countable_isNTuple hG' t₀ i n).image (orbitClosure G)) hinf).symm
        ⟨orbitClosure G t, ⟨t, ht, rfl⟩⟩) := by
  classical
  have hnot : ¬ (orbitClosure G '' {s : Fin (n + 1) → X | IsNTuple G' t₀ i n s}).Finite := hinf
  rw [bMap]; simp only [ht, ↓reduceDIte, hnot]

end BMapConstruction

/-- Combinatorial property bundle characterizing the scale `L > 9` and maps `b`, `c`
associated with `(G, G', t₀, C, lam)`. -/
structure IsCombinatorialMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G) (t₀ : ℕ → X)
    (C : ℝ) (lam : ℕ → ℝ) (L : ℝ)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ) : Prop where
  /-- Base separation constant `L > 9`. -/
  nine_lt_L : 9 < L
  /-- Distinct `(i, n)` blocks take distinct `b`-values on `IsNTuple`. -/
  b_ne_of_ne : ∀ {i₁ i₂ n₁ n₂ : ℕ} {s : Fin (n₁ + 1) → X} {t : Fin (n₂ + 1) → X},
    IsNTuple G' t₀ i₁ n₁ s → IsNTuple G' t₀ i₂ n₂ t → (i₁, n₁) ≠ (i₂, n₂) → b i₁ s ≠ b i₂ t
  /-- Within a block `(i, n)`, `b` separates tuples precisely by `orbitClosure G`. -/
  b_eq_iff_orbitClosure : ∀ {i n : ℕ} {s t : Fin (n + 1) → X},
    IsNTuple G' t₀ i n s → IsNTuple G' t₀ i n t →
    (b i s = b i t ↔ orbitClosure G s = orbitClosure G t)
  /-- Every exponent value `c i n` is a multiple of `3`. -/
  c_dvd_three : ∀ i n : ℕ, 3 ∣ c i n
  /-- `c` is injective on pairs `(i, n)` with `1 ≤ n`. -/
  c_eq_iff : ∀ {i₁ i₂ n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → (c i₁ n₁ = c i₂ n₂ ↔ (i₁, n₁) = (i₂, n₂))
  /-- Summability of `L ^ (-(n + 1 : ℤ))`. -/
  summable_inv_pow_L : Summable (fun n : ℕ ↦ L ^ (-(n + 1 : ℤ)))
  /-- Geometric-tail bound `∑' n, L ^ (-(n + 1 : ℤ)) < C - lam 0`. -/
  tsum_inv_pow_L_lt : ∑' n : ℕ, L ^ (-(n + 1 : ℤ)) < C - lam 0
  /-- Interval localization `b i t ∈ [L ^ (c i n - 1), L ^ (c i n)]`. -/
  b_mem_Icc : ∀ {i n : ℕ} {t : Fin (n + 1) → X}, IsNTuple G' t₀ i n t →
    L ^ ((c i n : ℤ) - 1) ≤ b i t ∧ b i t ≤ L ^ (c i n : ℤ)
  /-- Strict increasing finite (ending at `L ^ c`) or infinite (converging to `L ^ c`)
  enumeration of `b`-values in each `(i, n)` block. -/
  b_enum : ∀ {i n : ℕ}, 1 ≤ n →
    (∃ (K : ℕ) (k : Fin (K + 1) → ℝ), StrictMono k ∧
      Set.range k = b i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      k (Fin.last K) = L ^ (c i n : ℕ)) ∨
    (∃ k : ℕ → ℝ, StrictMono k ∧
      Set.range k = b i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      Tendsto k atTop (𝓝 (L ^ (c i n : ℕ))))
  /-- Lower bound `L ^ (3 * (i + n) - 1) ≤ b i t`. -/
  pow_le_b : ∀ {i n : ℕ} {t : Fin (n + 1) → X}, IsNTuple G' t₀ i n t →
    (L : ℝ) ^ (3 * ((i + n : ℕ) : ℤ) - 1) ≤ b i t
  /-- One-step extension growth `L * b i (t'|_0^n) < b i t'`. -/
  mul_lt_extend : ∀ {i n : ℕ} {t' : Fin (n + 1 + 1) → X},
    1 ≤ n → IsNTuple G' t₀ i (n + 1) t' →
    L * b i (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) < b i t'
  /-- One-step exponent jump `L ^ (c i n + 2) ≤ b i t'`. -/
  pow_add_two_le_extend : ∀ {i n : ℕ} {t' : Fin (n + 1 + 1) → X},
    1 ≤ n → IsNTuple G' t₀ i (n + 1) t' → L ^ ((c i n : ℤ) + 2) ≤ b i t'
  /-- Summability of `(b i (prefixTuple τ (m + 1)))⁻¹` along any infinite branch `τ`. -/
  infBranch_summable : ∀ {i : ℕ} {τ : ℕ → X},
    IsInfBranch G' t₀ i τ → Summable (fun m : ℕ ↦ (b i (prefixTuple τ (m + 1)))⁻¹)
  /-- Branch series bound `lam i + ∑' m, (b i (prefixTuple τ (m + 1)))⁻¹ < C`. -/
  infBranch_sum_lt : ∀ {i : ℕ} {τ : ℕ → X},
    IsInfBranch G' t₀ i τ → lam i + ∑' m : ℕ, (b i (prefixTuple τ (m + 1)))⁻¹ < C

section CombinatorialMapAPILCT2

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}
  {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ} {c : ℕ → ℕ → ℕ}

theorem IsCombinatorialMap.one_lt_L (h : IsCombinatorialMap G G' t₀ C lam L b c) : 1 < L :=
  lt_trans (by norm_num) h.nine_lt_L
theorem IsCombinatorialMap.one_le_L (h : IsCombinatorialMap G G' t₀ C lam L b c) : 1 ≤ L :=
  h.one_lt_L.le
theorem IsCombinatorialMap.pos_L (h : IsCombinatorialMap G G' t₀ C lam L b c) : 0 < L :=
  lt_trans zero_lt_one h.one_lt_L
theorem IsCombinatorialMap.b_pos (h : IsCombinatorialMap G G' t₀ C lam L b c)
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) : 0 < b i t :=
  lt_of_lt_of_le (zpow_pos h.pos_L _) (h.b_mem_Icc ht).1
theorem IsCombinatorialMap.b_le_pow (h : IsCombinatorialMap G G' t₀ C lam L b c)
    {i n : ℕ} {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) : b i t ≤ L ^ (c i n : ℕ) := by
  simpa using (h.b_mem_Icc ht).2
theorem IsCombinatorialMap.index_eq_of_b_eq (h : IsCombinatorialMap G G' t₀ C lam L b c)
    {i₁ i₂ n₁ n₂ : ℕ} {s : Fin (n₁ + 1) → X} {t : Fin (n₂ + 1) → X}
    (hs : IsNTuple G' t₀ i₁ n₁ s) (ht : IsNTuple G' t₀ i₂ n₂ t) (hb : b i₁ s = b i₂ t) :
    (i₁, n₁) = (i₂, n₂) := by by_contra hne; exact h.b_ne_of_ne hs ht hne hb
theorem IsCombinatorialMap.eq_and_orbitClosure_of_b_eq (h : IsCombinatorialMap G G' t₀ C lam L b c)
    {i₁ i₂ n : ℕ} {s t : Fin (n + 1) → X} (hs : IsNTuple G' t₀ i₁ n s)
    (ht : IsNTuple G' t₀ i₂ n t) (hb : b i₁ s = b i₂ t) :
    i₁ = i₂ ∧ orbitClosure G s = orbitClosure G t := by
  have hi : i₁ = i₂ := congrArg Prod.fst (h.index_eq_of_b_eq hs ht hb)
  subst hi; exact ⟨rfl, (h.b_eq_iff_orbitClosure hs ht).mp hb⟩
theorem IsCombinatorialMap.b_eq_iff_eq_and_orbitClosure
    (h : IsCombinatorialMap G G' t₀ C lam L b c) {i₁ i₂ n : ℕ} {s t : Fin (n + 1) → X}
    (hs : IsNTuple G' t₀ i₁ n s) (ht : IsNTuple G' t₀ i₂ n t) :
    b i₁ s = b i₂ t ↔ i₁ = i₂ ∧ orbitClosure G s = orbitClosure G t :=
  ⟨h.eq_and_orbitClosure_of_b_eq hs ht, fun ⟨hi, hst⟩ ↦ by
    subst hi; exact (h.b_eq_iff_orbitClosure hs ht).mpr hst⟩
theorem IsCombinatorialMap.b_eq_of_tupleAct (h : IsCombinatorialMap G G' t₀ C lam L b c)
    {i n : ℕ} {s t : Fin (n + 1) → X} (hs : IsNTuple G' t₀ i n s) (ht : IsNTuple G' t₀ i n t)
    (g : G) (hg : tupleAct g.1 s = t) : b i s = b i t :=
  (h.b_eq_iff_orbitClosure hs ht).mpr (by rw [← hg, orbitClosure_tupleAct])
theorem IsCombinatorialMap.b_tupleAct_gPrime (h : IsCombinatorialMap G G' t₀ C lam L b c)
    {i n : ℕ} {s : Fin (n + 1) → X} (hs : IsNTuple G' t₀ i n s) (g : G') :
    b i (tupleAct (g : LatticeIsometry C₀(X, ℝ)) s) = b i s :=
  (h.b_eq_of_tupleAct hs (hs.tupleAct g) (g : G) rfl).symm

/-- Infinite `orbitClosure G` classes in `IsNTuple G' t₀ i n` force `b i t < L ^ (c i n)`. -/
theorem IsCombinatorialMap.b_lt_pow_of_infinite (h : IsCombinatorialMap G G' t₀ C lam L b c)
    {i n : ℕ} (hn : 1 ≤ n)
    (hinf : (orbitClosure G '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t}).Infinite)
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) : b i t < L ^ (c i n : ℕ) := by
  let S := {s : Fin (n + 1) → X | IsNTuple G' t₀ i n s}
  have hb_inf : (b i '' S).Infinite := fun hfin ↦ by
    let f : (b i '' S) → (orbitClosure G '' S) := fun y ↦ by
      classical exact ⟨orbitClosure G (y.2).choose, (y.2).choose, (y.2).choose_spec.1, rfl⟩
    have hsurj : Function.Surjective f := by
      rintro ⟨_, s, hs, rfl⟩; refine ⟨⟨b i s, s, hs, rfl⟩, Subtype.ext ?_⟩
      classical dsimp only [f]
      have hspec := (⟨s, hs, rfl⟩ : b i s ∈ b i '' S).choose_spec
      exact (h.b_eq_iff_orbitClosure hspec.1 hs).mp hspec.2
    have : Finite (b i '' S) := hfin.to_subtype
    exact hinf (Set.finite_coe_iff.mp (Finite.of_surjective f hsurj))
  rcases h.b_enum hn with ⟨_, k, -, hrange, -⟩ | ⟨k, hk_mono, hrange, hk_tend⟩
  · exact absurd (hrange ▸ Set.finite_range k) hb_inf
  · obtain ⟨m, hm⟩ := (hrange ▸ ⟨t, ht, rfl⟩ : b i t ∈ Set.range k)
    rw [← hm]
    exact lt_of_lt_of_le (hk_mono (Nat.lt_succ_self m))
      (ge_of_tendsto hk_tend (Filter.eventually_atTop.mpr ⟨m + 1, fun _ hr ↦ hk_mono.monotone hr⟩))

end CombinatorialMapAPILCT2

theorem IsCombinatorialMap.b_eq_iff_mem_orbitClosure {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G}
    {t₀ : ℕ → X} {C : ℝ} {lam : ℕ → ℝ} {L : ℝ} {b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ}
    {c : ℕ → ℕ → ℕ} (h : IsCombinatorialMap G G' t₀ C lam L b c)
    (hG : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    {i n : ℕ} {s t : Fin (n + 1) → X} (hs : IsNTuple G' t₀ i n s) (ht : IsNTuple G' t₀ i n t) :
    b i s = b i t ↔ s ∈ orbitClosure G t :=
  (h.b_eq_iff_orbitClosure hs ht).trans (mem_orbitClosure_iff_orbitClosure_eq hG).symm

section BMapProofHelpers

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}

private lemma bMap_eq_of_isNTuple {L : ℝ} (hL : 1 < L) (hG' : Countable G') {i n : ℕ}
    {s t : Fin (n + 1) → X} (hs : IsNTuple G' t₀ i n s) (ht : IsNTuple G' t₀ i n t) :
    bMap G G' t₀ L hG' i s = bMap G G' t₀ L hG' i t ↔ orbitClosure G s = orbitClosure G t := by
  have hpow : Function.Injective (fun x : ℝ ↦ L ^ x) :=
    StrictMono.injective fun _ _ hab ↦ Real.rpow_lt_rpow_of_exponent_lt hL hab
  by_cases hfin : (orbitClosure G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Finite
  · rw [bMap_eq_fin hs hfin, bMap_eq_fin ht hfin, hpow.eq_iff,
      (expFin_strictMono (hfin.toFinset.card - 1) (cMap i n)).injective.eq_iff,
      (finClassEquiv hfin ⟨orbitClosure G s, s, hs, rfl⟩).symm.injective.eq_iff]
    simp [Subtype.ext_iff]
  · have hinf : (orbitClosure G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Infinite := hfin
    rw [bMap_eq_inf hs hinf, bMap_eq_inf ht hinf, hpow.eq_iff,
      (expInf_strictMono (cMap i n)).injective.eq_iff,
      (infClassEquiv ((countable_isNTuple hG' t₀ i n).image (orbitClosure G))
        hinf).symm.injective.eq_iff]
    simp [Subtype.ext_iff]
private lemma bMap_mem_Icc {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i n : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) :
    L ^ ((cMap i n : ℤ) - 1) ≤ bMap G G' t₀ L hG' i t ∧
      bMap G G' t₀ L hG' i t ≤ L ^ (cMap i n : ℤ) := by
  rw [show L ^ ((cMap i n : ℤ) - 1) = L ^ ((cMap i n : ℝ) - 1) by
      rw [← Real.rpow_intCast]; push_cast; rfl,
    show L ^ (cMap i n : ℤ) = L ^ (cMap i n : ℝ) by rw [← Real.rpow_intCast]; push_cast; rfl]
  by_cases hfin : (orbitClosure G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Finite
  · rw [bMap_eq_fin ht hfin]
    exact ⟨Real.rpow_le_rpow_of_exponent_le h1L.le (expFin_mem_Icc _ _ _).1,
      Real.rpow_le_rpow_of_exponent_le h1L.le (expFin_mem_Icc _ _ _).2⟩
  · have hinf : (orbitClosure G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Infinite := hfin
    rw [bMap_eq_inf ht hinf]
    exact ⟨Real.rpow_le_rpow_of_exponent_le h1L.le (expInf_mem_Ico _ _).1,
      Real.rpow_le_rpow_of_exponent_le h1L.le (expInf_mem_Ico _ _).2.le⟩
private lemma bMap_enum {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i n : ℕ} (hn : 1 ≤ n) :
    (∃ (K : ℕ) (k : Fin (K + 1) → ℝ), StrictMono k ∧
      Set.range k = bMap G G' t₀ L hG' i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      k (Fin.last K) = L ^ (cMap i n : ℕ)) ∨
    (∃ k : ℕ → ℝ, StrictMono k ∧
      Set.range k = bMap G G' t₀ L hG' i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      Tendsto k atTop (𝓝 (L ^ (cMap i n : ℕ)))) := by
  let Classes : Set (Set (Fin (n + 1) → X)) := orbitClosure G '' {u | IsNTuple G' t₀ i n u}
  have hC_ne : Classes.Nonempty := ⟨orbitClosure G (fun k ↦ t₀ (i + k.1)),
    ⟨fun k ↦ t₀ (i + k.1), ⟨hn, fun k ↦ self_mem_gPrimeOrbit G' _⟩, rfl⟩⟩
  by_cases hfin : Classes.Finite
  · left; let K := hfin.toFinset.card - 1; let e := finClassEquiv hfin hC_ne
    refine ⟨K, fun idx ↦ L ^ expFin K (cMap i n) idx,
      fun _ _ hab ↦ Real.rpow_lt_rpow_of_exponent_lt h1L (expFin_strictMono K _ hab),
      ?_, by simp [expFin_last]⟩
    ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨idx, rfl⟩; obtain ⟨u, hu, hu_eq⟩ := hfin.mem_toFinset.mp (e idx).2; refine ⟨u, hu, ?_⟩
      rw [bMap_eq_fin hu hfin, show (⟨orbitClosure G u, _⟩ : hfin.toFinset) = e idx from
        Subtype.ext hu_eq, Equiv.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e.symm ⟨orbitClosure G u, hfin.mem_toFinset.mpr ⟨u, hu, rfl⟩⟩,
        (bMap_eq_fin hu hfin).symm⟩
  · right; have hinf : Classes.Infinite := hfin
    let e := infClassEquiv ((countable_isNTuple hG' t₀ i n).image (orbitClosure G)) hinf
    refine ⟨fun idx ↦ L ^ expInf (cMap i n) idx,
      fun _ _ hab ↦ Real.rpow_lt_rpow_of_exponent_lt h1L (expInf_strictMono _ hab), ?_, ?_⟩
    · ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]; constructor
      · rintro ⟨idx, rfl⟩; obtain ⟨u, hu, hu_eq⟩ := (e idx).2; refine ⟨u, hu, ?_⟩
        rw [bMap_eq_inf hu hinf, show (⟨orbitClosure G u, ⟨u, hu, rfl⟩⟩ : Classes) = e idx from
          Subtype.ext hu_eq, Equiv.symm_apply_apply]
      · rintro ⟨u, hu, rfl⟩
        exact ⟨e.symm ⟨orbitClosure G u, ⟨u, hu, rfl⟩⟩, (bMap_eq_inf hu hinf).symm⟩
    · rw [← Real.rpow_natCast]
      exact ((Real.continuous_const_rpow (zero_lt_one.trans h1L).ne').tendsto _).comp
        (expInf_tendsto (cMap i n))
private lemma bMap_mul_lt_extend {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i n : ℕ}
    (hn : 1 ≤ n) {t' : Fin (n + 1 + 1) → X} (ht' : IsNTuple G' t₀ i (n + 1) t') :
    L * bMap G G' t₀ L hG' i (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) <
      bMap G G' t₀ L hG' i t' := by
  have h0L : 0 < L := zero_lt_one.trans h1L
  have ht : IsNTuple G' t₀ i n (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) := by
    simpa using ht'.slice (a := 0) (b := n) hn (Nat.le_succ n)
  have hmul1 := (mul_le_mul_of_nonneg_left (bMap_mem_Icc h1L hG' ht).2 h0L.le).trans_eq
    (by rw [zpow_add_one₀ h0L.ne', mul_comm] : L * L ^ (cMap i n : ℤ) = L ^ ((cMap i n : ℤ) + 1))
  have hle3 : L ^ ((cMap i n : ℤ) + 2) ≤ L ^ ((cMap i (n + 1) : ℤ) - 1) :=
    zpow_le_zpow_right₀ h1L.le (by have hc := cMap_add_three_le_succ i n; omega)
  exact hmul1.trans_lt ((zpow_lt_zpow_right₀ h1L (by omega :
    (cMap i n : ℤ) + 1 < (cMap i n : ℤ) + 2)).trans_le (hle3.trans (bMap_mem_Icc h1L hG' ht').1))
private lemma bMap_infBranch_pow_lt {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i : ℕ}
    {τ : ℕ → X} (hτ : IsInfBranch G' t₀ i τ) (m : ℕ) :
    L ^ (m + 1 : ℕ) < bMap G G' t₀ L hG' i (prefixTuple τ (m + 1)) := by
  induction m with
  | zero =>
    have hc : 1 ≤ tableIdx i 1 := tableIdx_pos le_rfl
    have hle : (2 : ℤ) ≤ (cMap i 1 : ℤ) - 1 := by rw [cMap_def]; omega
    exact (by simpa using zpow_lt_zpow_right₀ h1L (by omega : (1 : ℤ) < 2) :
      L ^ (1 : ℕ) < L ^ (2 : ℤ)).trans_le ((zpow_le_zpow_right₀ h1L.le hle).trans
        (bMap_mem_Icc h1L hG' (hτ.isNTuple_prefixTuple (m := 1) le_rfl)).1)
  | succ m ih =>
    have hext := bMap_mul_lt_extend h1L hG' (by omega : 1 ≤ m + 1)
      (hτ.isNTuple_prefixTuple (m := m + 2) (by omega))
    rw [tupleSlice_prefixTuple_succ] at hext
    exact ((by ring : L ^ (m + 2 : ℕ) = L * L ^ (m + 1 : ℕ)) ▸
      mul_lt_mul_of_pos_left ih (zero_lt_one.trans h1L)).trans hext

end BMapProofHelpers

/-- The explicit construction `(bScaleL C lam, bMap, cMap)` satisfies all properties of
`IsCombinatorialMap`. -/
theorem isCombinatorialMap_bMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G)
    (hG' : Countable G') (t₀ : ℕ → X) {C : ℝ} {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam0 : lam 0 < C) :
    IsCombinatorialMap G G' t₀ C lam (bScaleL C lam)
      (bMap G G' t₀ (bScaleL C lam) hG') cMap := by
  let L := bScaleL C lam
  have h9L : 9 < L := nine_lt_bScaleL C lam
  have h1L : 1 < L := lt_trans (by norm_num) h9L
  have h0L : 0 < L := zero_lt_one.trans h1L
  have hbranch : ∀ {i : ℕ} {τ : ℕ → X}, IsInfBranch G' t₀ i τ →
      Summable (fun m : ℕ ↦ (bMap G G' t₀ L hG' i (prefixTuple τ (m + 1)))⁻¹) ∧
      lam i + ∑' m : ℕ, (bMap G G' t₀ L hG' i (prefixTuple τ (m + 1)))⁻¹ < C := fun {i τ} hτ ↦ by
    have hs_L := summable_inv_pow_bScaleL C lam
    have hle : ∀ m : ℕ, (bMap G G' t₀ L hG' i (prefixTuple τ (m + 1)))⁻¹ ≤ L ^ (-(m + 1 : ℤ)) :=
      fun m ↦ by
        rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos h0L (m + 1)) (bMap_infBranch_pow_lt h1L hG' hτ m).le
    have hsum := Summable.of_nonneg_of_le (fun m ↦ inv_nonneg.mpr
      (lt_trans (pow_pos h0L (m + 1)) (bMap_infBranch_pow_lt h1L hG' hτ m)).le) hle hs_L
    have htsum := hsum.tsum_le_tsum hle hs_L
    have hlam := hlam_anti (Nat.zero_le i); have hlt := tsum_inv_pow_bScaleL_lt hlam0
    exact ⟨hsum, by linarith⟩
  refine ⟨h9L, fun {i₁ i₂ n₁ n₂ s t} hs ht hne ↦ ?_, bMap_eq_of_isNTuple h1L hG', cMap_dvd_three,
      cMap_eq_iff, summable_inv_pow_bScaleL C lam, tsum_inv_pow_bScaleL_lt hlam0,
      bMap_mem_Icc h1L hG', bMap_enum h1L hG', fun {i n _} ht ↦ ?_, fun hn ht' ↦
        bMap_mul_lt_extend h1L hG' hn ht', fun {i n _} _ ht' ↦ (zpow_le_zpow_right₀ h1L.le
        (by have hc := cMap_add_three_le_succ i n; omega)).trans (bMap_mem_Icc h1L hG' ht').1,
      fun hτ ↦ (hbranch hτ).1, fun hτ ↦ (hbranch hτ).2⟩
  · have hcn : cMap i₁ n₁ ≠ cMap i₂ n₂ := fun heq ↦ hne ((cMap_eq_iff hs.1 ht.1).mp heq)
    obtain ⟨k₁, hk₁⟩ := cMap_dvd_three i₁ n₁; obtain ⟨k₂, hk₂⟩ := cMap_dvd_three i₂ n₂
    rcases lt_or_gt_of_ne hcn with hlt | hgt
    · exact (lt_of_le_of_lt (bMap_mem_Icc h1L hG' hs).2
        (lt_of_lt_of_le (zpow_lt_zpow_right₀ h1L (by omega)) (bMap_mem_Icc h1L hG' ht).1)).ne
    · exact (lt_of_le_of_lt (bMap_mem_Icc h1L hG' ht).2
        (lt_of_lt_of_le (zpow_lt_zpow_right₀ h1L (by omega)) (bMap_mem_Icc h1L hG' hs).1)).ne'
  · have h3 : ((3 * (i + n) : ℕ) : ℤ) ≤ (cMap i n : ℤ) :=
      Int.ofNat_le.mpr (three_mul_add_le_cMap ht.1)
    push_cast at h3; exact (zpow_le_zpow_right₀ h1L.le (by omega)).trans (bMap_mem_Icc h1L hG' ht).1

/-- Existence of the combinatorial scale `L > 9` and maps `b`, `c` satisfying all properties of
`IsCombinatorialMap`. -/
theorem exists_combinatorialMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G)
    (hG' : Countable G') (t₀ : ℕ → X) {C : ℝ} {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam0 : lam 0 < C) :
    ∃ (L : ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ),
      IsCombinatorialMap G G' t₀ C lam L b c :=
  ⟨bScaleL C lam, bMap G G' t₀ (bScaleL C lam) hG', cMap,
    isCombinatorialMap_bMap G G' hG' t₀ hlam_anti hlam0⟩

section OrbitCombinatorialMap

private noncomputable def gOrbit {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {m : ℕ} (t : Fin m → X) :
    Set (Fin m → X) :=
  Set.range fun g : G ↦ tupleAct g.1 t

private lemma gOrbit_eq_iff {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (G : Subgroup (LatticeIsometry C₀(X, ℝ))) {m : ℕ} {s t : Fin m → X} :
    gOrbit G s = gOrbit G t ↔ ∃ g : G, tupleAct g.1 s = t := by
  constructor
  · intro heq
    have ht : t ∈ gOrbit G s := heq ▸ ⟨1, by simp⟩
    rcases ht with ⟨g, hg⟩; exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    ext u; simp only [gOrbit, Set.mem_range]; constructor
    · rintro ⟨h, rfl⟩
      exact ⟨g⁻¹ * h, by rw [Subgroup.coe_mul, Subgroup.coe_inv, tupleAct_mul, tupleAct_inv_apply]⟩
    · rintro ⟨h, rfl⟩
      exact ⟨g * h, by rw [Subgroup.coe_mul, tupleAct_mul]⟩

/-- Explicit construction of the combinatorial map partitioning `IsNTuple G' t₀ i n` by literal
`G`-orbits (`b i s = b i t ↔ ∃ g : G, tupleAct g.1 s = t`). -/
noncomputable def orbitBMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G) (t₀ : ℕ → X)
    (L : ℝ) (hG' : Countable G') {n : ℕ} (i : ℕ) (t : Fin (n + 1) → X) : ℝ := by
  classical
  exact if ht : IsNTuple G' t₀ i n t then
    let Classes : Set (Set (Fin (n + 1) → X)) := gOrbit G '' {s | IsNTuple G' t₀ i n s}
    if hfin : Classes.Finite then
      L ^ expFin (hfin.toFinset.card - 1) (cMap i n)
        ((finClassEquiv hfin ⟨gOrbit G t, t, ht, rfl⟩).symm
          ⟨gOrbit G t, hfin.mem_toFinset.mpr ⟨t, ht, rfl⟩⟩)
    else
      let hcount : Classes.Countable := (countable_isNTuple hG' t₀ i n).image (gOrbit G)
      L ^ expInf (cMap i n) ((infClassEquiv hcount hfin).symm ⟨gOrbit G t, ⟨t, ht, rfl⟩⟩)
  else 0

/-- Combinatorial property bundle with literal `G`-orbit separation
`b i s = b i t ↔ ∃ g : G, tupleAct g.1 s = t` on `IsNTuple`. -/
structure IsOrbitCombinatorialMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G) (t₀ : ℕ → X)
    (C : ℝ) (lam : ℕ → ℝ) (L : ℝ)
    (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ) : Prop where
  /-- Base separation constant `L > 9`. -/
  nine_lt_L : 9 < L
  /-- Distinct `(i, n)` blocks take distinct `b`-values on `IsNTuple`. -/
  b_ne_of_ne : ∀ {i₁ i₂ n₁ n₂ : ℕ} {s : Fin (n₁ + 1) → X} {t : Fin (n₂ + 1) → X},
    IsNTuple G' t₀ i₁ n₁ s → IsNTuple G' t₀ i₂ n₂ t → (i₁, n₁) ≠ (i₂, n₂) → b i₁ s ≠ b i₂ t
  /-- Within a block `(i, n)`, `b` separates tuples precisely by `G`-orbits. -/
  b_eq_iff_orbit : ∀ {i n : ℕ} {s t : Fin (n + 1) → X},
    IsNTuple G' t₀ i n s → IsNTuple G' t₀ i n t →
    (b i s = b i t ↔ ∃ g : G, tupleAct g.1 s = t)
  /-- Every exponent value `c i n` is a multiple of `3`. -/
  c_dvd_three : ∀ i n : ℕ, 3 ∣ c i n
  /-- `c` is injective on pairs `(i, n)` with `1 ≤ n`. -/
  c_eq_iff : ∀ {i₁ i₂ n₁ n₂ : ℕ}, 1 ≤ n₁ → 1 ≤ n₂ → (c i₁ n₁ = c i₂ n₂ ↔ (i₁, n₁) = (i₂, n₂))
  /-- Summability of `L ^ (-(n + 1 : ℤ))`. -/
  summable_inv_pow_L : Summable (fun n : ℕ ↦ L ^ (-(n + 1 : ℤ)))
  /-- Geometric-tail bound `∑' n, L ^ (-(n + 1 : ℤ)) < C - lam 0`. -/
  tsum_inv_pow_L_lt : ∑' n : ℕ, L ^ (-(n + 1 : ℤ)) < C - lam 0
  /-- Interval localization `b i t ∈ [L ^ (c i n - 1), L ^ (c i n)]`. -/
  b_mem_Icc : ∀ {i n : ℕ} {t : Fin (n + 1) → X}, IsNTuple G' t₀ i n t →
    L ^ ((c i n : ℤ) - 1) ≤ b i t ∧ b i t ≤ L ^ (c i n : ℤ)
  /-- Strict increasing finite (ending at `L ^ c`) or infinite (converging to `L ^ c`)
  enumeration of `b`-values in each `(i, n)` block. -/
  b_enum : ∀ {i n : ℕ}, 1 ≤ n →
    (∃ (K : ℕ) (k : Fin (K + 1) → ℝ), StrictMono k ∧
      Set.range k = b i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      k (Fin.last K) = L ^ (c i n : ℕ)) ∨
    (∃ k : ℕ → ℝ, StrictMono k ∧
      Set.range k = b i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      Tendsto k atTop (𝓝 (L ^ (c i n : ℕ))))
  /-- Lower bound `L ^ (3 * (i + n) - 1) ≤ b i t`. -/
  pow_le_b : ∀ {i n : ℕ} {t : Fin (n + 1) → X}, IsNTuple G' t₀ i n t →
    (L : ℝ) ^ (3 * ((i + n : ℕ) : ℤ) - 1) ≤ b i t
  /-- One-step extension growth `L * b i (t'|_0^n) < b i t'`. -/
  mul_lt_extend : ∀ {i n : ℕ} {t' : Fin (n + 1 + 1) → X},
    1 ≤ n → IsNTuple G' t₀ i (n + 1) t' →
    L * b i (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) < b i t'
  /-- Summability of `(b i (prefixTuple τ (m + 1)))⁻¹` along any infinite branch `τ`. -/
  infBranch_summable : ∀ {i : ℕ} {τ : ℕ → X},
    IsInfBranch G' t₀ i τ → Summable (fun m : ℕ ↦ (b i (prefixTuple τ (m + 1)))⁻¹)
  /-- Branch series bound `lam i + ∑' m, (b i (prefixTuple τ (m + 1)))⁻¹ < C`. -/
  infBranch_sum_lt : ∀ {i : ℕ} {τ : ℕ → X},
    IsInfBranch G' t₀ i τ → lam i + ∑' m : ℕ, (b i (prefixTuple τ (m + 1)))⁻¹ < C

section OrbitBMapHelpers

variable {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
  {G : Subgroup (LatticeIsometry C₀(X, ℝ))} {G' : Subgroup G} {t₀ : ℕ → X}

private lemma orbitBMap_eq_fin {L : ℝ} {hG' : Countable G'} {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t)
    (hfin : (gOrbit G '' {s : Fin (n + 1) → X | IsNTuple G' t₀ i n s}).Finite) :
    orbitBMap G G' t₀ L hG' i t = L ^ expFin (hfin.toFinset.card - 1) (cMap i n)
      ((finClassEquiv hfin ⟨gOrbit G t, t, ht, rfl⟩).symm
        ⟨gOrbit G t, hfin.mem_toFinset.mpr ⟨t, ht, rfl⟩⟩) := by
  classical rw [orbitBMap]; simp only [ht, ↓reduceDIte, hfin]

private lemma orbitBMap_eq_inf {L : ℝ} {hG' : Countable G'} {i n : ℕ} {t : Fin (n + 1) → X}
    (ht : IsNTuple G' t₀ i n t)
    (hinf : (gOrbit G '' {s : Fin (n + 1) → X | IsNTuple G' t₀ i n s}).Infinite) :
    orbitBMap G G' t₀ L hG' i t = L ^ expInf (cMap i n)
      ((infClassEquiv ((countable_isNTuple hG' t₀ i n).image (gOrbit G)) hinf).symm
        ⟨gOrbit G t, ⟨t, ht, rfl⟩⟩) := by
  classical
  have hnot : ¬ (gOrbit G '' {s : Fin (n + 1) → X | IsNTuple G' t₀ i n s}).Finite := hinf
  rw [orbitBMap]; simp only [ht, ↓reduceDIte, hnot]

private lemma orbitBMap_eq_of_isNTuple {L : ℝ} (hL : 1 < L) (hG' : Countable G') {i n : ℕ}
    {s t : Fin (n + 1) → X} (hs : IsNTuple G' t₀ i n s) (ht : IsNTuple G' t₀ i n t) :
    orbitBMap G G' t₀ L hG' i s = orbitBMap G G' t₀ L hG' i t ↔
      ∃ g : G, tupleAct g.1 s = t := by
  rw [← gOrbit_eq_iff]
  have hpow : Function.Injective (fun x : ℝ ↦ L ^ x) :=
    StrictMono.injective fun _ _ hab ↦ Real.rpow_lt_rpow_of_exponent_lt hL hab
  by_cases hfin : (gOrbit G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Finite
  · rw [orbitBMap_eq_fin hs hfin, orbitBMap_eq_fin ht hfin, hpow.eq_iff,
      (expFin_strictMono (hfin.toFinset.card - 1) (cMap i n)).injective.eq_iff,
      (finClassEquiv hfin ⟨gOrbit G s, s, hs, rfl⟩).symm.injective.eq_iff]
    simp [Subtype.ext_iff]
  · have hinf : (gOrbit G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Infinite := hfin
    rw [orbitBMap_eq_inf hs hinf, orbitBMap_eq_inf ht hinf, hpow.eq_iff,
      (expInf_strictMono (cMap i n)).injective.eq_iff,
      (infClassEquiv ((countable_isNTuple hG' t₀ i n).image (gOrbit G))
        hinf).symm.injective.eq_iff]
    simp [Subtype.ext_iff]

private lemma orbitBMap_mem_Icc {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i n : ℕ}
    {t : Fin (n + 1) → X} (ht : IsNTuple G' t₀ i n t) :
    L ^ ((cMap i n : ℤ) - 1) ≤ orbitBMap G G' t₀ L hG' i t ∧
      orbitBMap G G' t₀ L hG' i t ≤ L ^ (cMap i n : ℤ) := by
  rw [show L ^ ((cMap i n : ℤ) - 1) = L ^ ((cMap i n : ℝ) - 1) by
      rw [← Real.rpow_intCast]; push_cast; rfl,
    show L ^ (cMap i n : ℤ) = L ^ (cMap i n : ℝ) by rw [← Real.rpow_intCast]; push_cast; rfl]
  by_cases hfin : (gOrbit G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Finite
  · rw [orbitBMap_eq_fin ht hfin]
    exact ⟨Real.rpow_le_rpow_of_exponent_le h1L.le (expFin_mem_Icc _ _ _).1,
      Real.rpow_le_rpow_of_exponent_le h1L.le (expFin_mem_Icc _ _ _).2⟩
  · have hinf : (gOrbit G '' {u : Fin (n + 1) → X | IsNTuple G' t₀ i n u}).Infinite := hfin
    rw [orbitBMap_eq_inf ht hinf]
    exact ⟨Real.rpow_le_rpow_of_exponent_le h1L.le (expInf_mem_Ico _ _).1,
      Real.rpow_le_rpow_of_exponent_le h1L.le (expInf_mem_Ico _ _).2.le⟩

private lemma orbitBMap_enum {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i n : ℕ} (hn : 1 ≤ n) :
    (∃ (K : ℕ) (k : Fin (K + 1) → ℝ), StrictMono k ∧
      Set.range k = orbitBMap G G' t₀ L hG' i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      k (Fin.last K) = L ^ (cMap i n : ℕ)) ∨
    (∃ k : ℕ → ℝ, StrictMono k ∧
      Set.range k = orbitBMap G G' t₀ L hG' i '' {t : Fin (n + 1) → X | IsNTuple G' t₀ i n t} ∧
      Tendsto k atTop (𝓝 (L ^ (cMap i n : ℕ)))) := by
  let Classes : Set (Set (Fin (n + 1) → X)) := gOrbit G '' {u | IsNTuple G' t₀ i n u}
  have hC_ne : Classes.Nonempty := ⟨gOrbit G (fun k ↦ t₀ (i + k.1)),
    ⟨fun k ↦ t₀ (i + k.1), ⟨hn, fun k ↦ self_mem_gPrimeOrbit G' _⟩, rfl⟩⟩
  by_cases hfin : Classes.Finite
  · left; let K := hfin.toFinset.card - 1; let e := finClassEquiv hfin hC_ne
    refine ⟨K, fun idx ↦ L ^ expFin K (cMap i n) idx,
      fun _ _ hab ↦ Real.rpow_lt_rpow_of_exponent_lt h1L (expFin_strictMono K _ hab),
      ?_, by simp [expFin_last]⟩
    ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]; constructor
    · rintro ⟨idx, rfl⟩; obtain ⟨u, hu, hu_eq⟩ := hfin.mem_toFinset.mp (e idx).2; refine ⟨u, hu, ?_⟩
      rw [orbitBMap_eq_fin hu hfin, show (⟨gOrbit G u, _⟩ : hfin.toFinset) = e idx from
        Subtype.ext hu_eq, Equiv.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨e.symm ⟨gOrbit G u, hfin.mem_toFinset.mpr ⟨u, hu, rfl⟩⟩,
        (orbitBMap_eq_fin hu hfin).symm⟩
  · right; have hinf : Classes.Infinite := hfin
    let e := infClassEquiv ((countable_isNTuple hG' t₀ i n).image (gOrbit G)) hinf
    refine ⟨fun idx ↦ L ^ expInf (cMap i n) idx,
      fun _ _ hab ↦ Real.rpow_lt_rpow_of_exponent_lt h1L (expInf_strictMono _ hab), ?_, ?_⟩
    · ext y; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]; constructor
      · rintro ⟨idx, rfl⟩; obtain ⟨u, hu, hu_eq⟩ := (e idx).2; refine ⟨u, hu, ?_⟩
        rw [orbitBMap_eq_inf hu hinf, show (⟨gOrbit G u, ⟨u, hu, rfl⟩⟩ : Classes) = e idx from
          Subtype.ext hu_eq, Equiv.symm_apply_apply]
      · rintro ⟨u, hu, rfl⟩
        exact ⟨e.symm ⟨gOrbit G u, ⟨u, hu, rfl⟩⟩, (orbitBMap_eq_inf hu hinf).symm⟩
    · rw [← Real.rpow_natCast]
      exact ((Real.continuous_const_rpow (zero_lt_one.trans h1L).ne').tendsto _).comp
        (expInf_tendsto (cMap i n))

private lemma orbitBMap_mul_lt_extend {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i n : ℕ}
    (hn : 1 ≤ n) {t' : Fin (n + 1 + 1) → X} (ht' : IsNTuple G' t₀ i (n + 1) t') :
    L * orbitBMap G G' t₀ L hG' i (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) <
      orbitBMap G G' t₀ L hG' i t' := by
  have h0L : 0 < L := zero_lt_one.trans h1L
  have ht : IsNTuple G' t₀ i n (tupleSlice t' 0 n (Nat.zero_le n) (Nat.le_succ n)) := by
    simpa using ht'.slice (a := 0) (b := n) hn (Nat.le_succ n)
  have hmul1 := (mul_le_mul_of_nonneg_left (orbitBMap_mem_Icc h1L hG' ht).2 h0L.le).trans_eq
    (by rw [zpow_add_one₀ h0L.ne', mul_comm] : L * L ^ (cMap i n : ℤ) = L ^ ((cMap i n : ℤ) + 1))
  have hle3 : L ^ ((cMap i n : ℤ) + 2) ≤ L ^ ((cMap i (n + 1) : ℤ) - 1) :=
    zpow_le_zpow_right₀ h1L.le (by have hc := cMap_add_three_le_succ i n; omega)
  exact hmul1.trans_lt ((zpow_lt_zpow_right₀ h1L (by omega :
    (cMap i n : ℤ) + 1 < (cMap i n : ℤ) + 2)).trans_le
      (hle3.trans (orbitBMap_mem_Icc h1L hG' ht').1))

private lemma orbitBMap_infBranch_pow_lt {L : ℝ} (h1L : 1 < L) (hG' : Countable G') {i : ℕ}
    {τ : ℕ → X} (hτ : IsInfBranch G' t₀ i τ) (m : ℕ) :
    L ^ (m + 1 : ℕ) < orbitBMap G G' t₀ L hG' i (prefixTuple τ (m + 1)) := by
  induction m with
  | zero =>
    have hc : 1 ≤ tableIdx i 1 := tableIdx_pos le_rfl
    have hle : (2 : ℤ) ≤ (cMap i 1 : ℤ) - 1 := by rw [cMap_def]; omega
    exact (by simpa using zpow_lt_zpow_right₀ h1L (by omega : (1 : ℤ) < 2) :
      L ^ (1 : ℕ) < L ^ (2 : ℤ)).trans_le ((zpow_le_zpow_right₀ h1L.le hle).trans
        (orbitBMap_mem_Icc h1L hG' (hτ.isNTuple_prefixTuple (m := 1) le_rfl)).1)
  | succ m ih =>
    have hext := orbitBMap_mul_lt_extend h1L hG' (by omega : 1 ≤ m + 1)
      (hτ.isNTuple_prefixTuple (m := m + 2) (by omega))
    rw [tupleSlice_prefixTuple_succ] at hext
    exact ((by ring : L ^ (m + 2 : ℕ) = L * L ^ (m + 1 : ℕ)) ▸
      mul_lt_mul_of_pos_left ih (zero_lt_one.trans h1L)).trans hext

end OrbitBMapHelpers

/-- Standalone proof that `(bScaleL C lam, orbitBMap, cMap)` satisfies all properties of
`IsOrbitCombinatorialMap` (with literal `G`-orbit equivalence on `IsNTuple`). -/
theorem isOrbitCombinatorialMap_orbitBMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G)
    (hG' : Countable G') (t₀ : ℕ → X) {C : ℝ} {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam0 : lam 0 < C) :
    IsOrbitCombinatorialMap G G' t₀ C lam (bScaleL C lam)
      (orbitBMap G G' t₀ (bScaleL C lam) hG') cMap := by
  let L := bScaleL C lam
  have h9L : 9 < L := nine_lt_bScaleL C lam
  have h1L : 1 < L := lt_trans (by norm_num) h9L
  have h0L : 0 < L := zero_lt_one.trans h1L
  have hbranch : ∀ {i : ℕ} {τ : ℕ → X}, IsInfBranch G' t₀ i τ →
      Summable (fun m : ℕ ↦ (orbitBMap G G' t₀ L hG' i (prefixTuple τ (m + 1)))⁻¹) ∧
      lam i + ∑' m : ℕ, (orbitBMap G G' t₀ L hG' i (prefixTuple τ (m + 1)))⁻¹ < C :=
    fun {i τ} hτ ↦ by
      have hs_L := summable_inv_pow_bScaleL C lam
      have hle : ∀ m : ℕ,
          (orbitBMap G G' t₀ L hG' i (prefixTuple τ (m + 1)))⁻¹ ≤ L ^ (-(m + 1 : ℤ)) := fun m ↦ by
        rw [show -(m + 1 : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos h0L (m + 1)) (orbitBMap_infBranch_pow_lt h1L hG' hτ m).le
      have hsum := Summable.of_nonneg_of_le (fun m ↦ inv_nonneg.mpr
        (lt_trans (pow_pos h0L (m + 1)) (orbitBMap_infBranch_pow_lt h1L hG' hτ m)).le) hle hs_L
      have htsum := hsum.tsum_le_tsum hle hs_L
      have hlam := hlam_anti (Nat.zero_le i); have hlt := tsum_inv_pow_bScaleL_lt hlam0
      exact ⟨hsum, by linarith⟩
  refine ⟨h9L, fun {i₁ i₂ n₁ n₂ s t} hs ht hne ↦ ?_, orbitBMap_eq_of_isNTuple h1L hG',
      cMap_dvd_three, cMap_eq_iff, summable_inv_pow_bScaleL C lam, tsum_inv_pow_bScaleL_lt hlam0,
      orbitBMap_mem_Icc h1L hG', orbitBMap_enum h1L hG', fun {i n _} ht ↦ ?_, fun hn ht' ↦
        orbitBMap_mul_lt_extend h1L hG' hn ht',
      fun hτ ↦ (hbranch hτ).1, fun hτ ↦ (hbranch hτ).2⟩
  · have hcn : cMap i₁ n₁ ≠ cMap i₂ n₂ := fun heq ↦ hne ((cMap_eq_iff hs.1 ht.1).mp heq)
    obtain ⟨k₁, hk₁⟩ := cMap_dvd_three i₁ n₁; obtain ⟨k₂, hk₂⟩ := cMap_dvd_three i₂ n₂
    rcases lt_or_gt_of_ne hcn with hlt | hgt
    · exact (lt_of_le_of_lt (orbitBMap_mem_Icc h1L hG' hs).2
        (lt_of_lt_of_le (zpow_lt_zpow_right₀ h1L (by omega))
          (orbitBMap_mem_Icc h1L hG' ht).1)).ne
    · exact (lt_of_le_of_lt (orbitBMap_mem_Icc h1L hG' ht).2
        (lt_of_lt_of_le (zpow_lt_zpow_right₀ h1L (by omega))
          (orbitBMap_mem_Icc h1L hG' hs).1)).ne'
  · have h3 : ((3 * (i + n) : ℕ) : ℤ) ≤ (cMap i n : ℤ) :=
      Int.ofNat_le.mpr (three_mul_add_le_cMap ht.1)
    push_cast at h3
    exact (zpow_le_zpow_right₀ h1L.le (by omega)).trans (orbitBMap_mem_Icc h1L hG' ht).1

/-- Existence of a combinatorial scale `L > 9` and maps `b`, `c` satisfying
`IsOrbitCombinatorialMap` (separating tuples in `IsNTuple` by literal `G`-orbits). -/
theorem exists_orbitCombinatorialMap {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] (G : Subgroup (LatticeIsometry C₀(X, ℝ))) (G' : Subgroup G)
    (hG' : Countable G') (t₀ : ℕ → X) {C : ℝ} {lam : ℕ → ℝ}
    (hlam_anti : Antitone lam) (hlam0 : lam 0 < C) :
    ∃ (L : ℝ) (b : ∀ {n : ℕ}, ℕ → (Fin (n + 1) → X) → ℝ) (c : ℕ → ℕ → ℕ),
      IsOrbitCombinatorialMap G G' t₀ C lam L b c :=
  ⟨bScaleL C lam, orbitBMap G G' t₀ (bScaleL C lam) hG', cMap,
    isOrbitCombinatorialMap_orbitBMap G G' hG' t₀ hlam_anti hlam0⟩

end OrbitCombinatorialMap

end Papers.arxiv_2405_11148

end
