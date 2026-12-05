module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. S. Podkorytov, "Homotopy similarity of
   maps. Maps of the circle", arXiv:2406.02526, https://arxiv.org/abs/2406.02526. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.CWComplex.Classical.Basic
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_2406_02526.ENR
public import Papers.arxiv_2406_02526.Ensembles
public import TauCeti.Topology.MappingSpace.Based

import PaperLib.Topology.CWComplex.SubcomplexLattice

/-!
# Stratified Diagonal Retractions and Open-Ball Coherent Perturbations

This module proves under standard Lean axioms that any pointwise order-`r`-coherent ensemble of
pointed continuous maps from a compact metric space `(X, x₀)` into a Hausdorff CW complex `(Y, y₀)`
can be perturbed by pointed homotopies to vanish uniformly on open neighborhoods
`{x₀} ∪ ⋃ x ∈ S, Metric.ball x ρ` for every finite subset `S ⊆ X` with `|S| ≤ r`.

Following the two-step topological construction behind Podkorytov's open-cover reduction:
1. We construct a continuous stratified diagonal retraction `Ψ_ε` on product Euclidean space
   `ι → EuclideanSpace ℝ (Fin M)` via a convex combination over equivalence relations on `ι` whose
   in-block diameter is `< min ε 1` and cross-block separation exceeds `δ > 0`, using a pigeonhole
   scale-gap argument on the connected-component partitions `graphSetoid z ((2 * (N + 1))^k * δ)`
   to prove strict positivity of the total partition weight everywhere.
2. Restricting the images of the maps to a compact finite subcomplex `E ⊆ C`, embedding `E` as a
   Euclidean neighborhood retract via `hasEuclideanNeighborhoodRetract_of_finite_cwComplex`, and
   interpolating `z ↦ (1 - t) z + t Ψ_ε(z)` inside the neighborhood `O` yields the desired
   open-ball coherent perturbation `exists_openBall_coherent_perturbation`.

## Main declarations

- `Papers.arxiv_2406_02526.exists_openBall_coherent_perturbation_cwSet`: uniform open-ball
  coherent perturbation for maps into any CW complex `C` in a Hausdorff ambient space `Z`.
- `Papers.arxiv_2406_02526.exists_openBall_coherent_perturbation`: specialization to Hausdorff
  spaces `Y` carrying a CW structure on `univ : Set Y`.

## Source correspondence

- Source file: `sim-1.tex` (`arXiv:2406.02526`), open-cover
  reduction invoked in §10 (`\cite[Corollary~6.2]{sim}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Metric Set Topology TauCeti
open scoped BigOperators unitInterval

namespace Papers.arxiv_2406_02526

/-! ### 1. Stratified Partition-Lattice Diagonal Retraction `Ψ_ε` -/

section StratifiedDiagonalRetraction

private lemma continuous_sum_finset {Z E : Type*} [TopologicalSpace Z] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {α : Type*} (s : Finset α) (f : α → Z → E)
    (hf : ∀ a ∈ s, Continuous (f a)) : Continuous (fun z ↦ ∑ a ∈ s, f a z) := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s has ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_sup'_finset {Z : Type*} [TopologicalSpace Z] {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → Z → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun z ↦ s.sup' hs (fun a ↦ f a z)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hne ih =>
    simp only [Finset.sup'_cons hne]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private lemma continuous_inf'_finset {Z : Type*} [TopologicalSpace Z] {α : Type*}
    (s : Finset α) (hs : s.Nonempty) (f : α → Z → ℝ) (hf : ∀ a ∈ s, Continuous (f a)) :
    Continuous (fun z ↦ s.inf' hs (fun a ↦ f a z)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hne ih =>
    simp only [Finset.inf'_cons hne]
    exact (hf a (Finset.mem_cons_self a s)).min
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

private def IsBoolEquiv {ι : Type*} (R : ι → ι → Bool) : Prop :=
  (∀ a, R a a = true) ∧ (∀ a b, R a b = true → R b a = true) ∧
    (∀ a b c, R a b = true → R b c = true → R a c = true)

private def partAvgBool {ι : Type*} [Fintype ι] {M : ℕ}
    (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) (i : ι) : EuclideanSpace ℝ (Fin M) :=
  let blk := Finset.univ.filter (fun j ↦ R i j = true)
  (blk.card : ℝ)⁻¹ • ∑ j ∈ blk, z j

private lemma partAvgBool_eq_of_rel {ι : Type*} [Fintype ι] {M : ℕ}
    {R : ι → ι → Bool} (hR : IsBoolEquiv R) (z : ι → EuclideanSpace ℝ (Fin M)) {i j : ι}
    (hij : R i j = true) : partAvgBool R z i = partAvgBool R z j := by
  dsimp only [partAvgBool]
  have hblk : Finset.univ.filter (fun k ↦ R i k = true) =
      Finset.univ.filter (fun k ↦ R j k = true) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hik ↦ hR.2.2 j i k (hR.2.1 i j hij) hik, fun hjk ↦ hR.2.2 i j k hij hjk⟩
  rw [hblk]

private lemma partAvgBool_const {ι : Type*} [Fintype ι] {M : ℕ}
    {R : ι → ι → Bool} (hR : IsBoolEquiv R) (v : EuclideanSpace ℝ (Fin M)) (i : ι) :
    partAvgBool R (fun _ ↦ v) i = v := by
  dsimp only [partAvgBool]
  set blk := Finset.univ.filter (fun j ↦ R i j = true)
  have hne : (blk.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.Nonempty.card_ne_zero
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hR.1 i⟩⟩
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hne, one_smul]

private lemma dist_partAvgBool_le {ι : Type*} [Fintype ι] {M : ℕ}
    {R : ι → ι → Bool} (hR : IsBoolEquiv R) (z : ι → EuclideanSpace ℝ (Fin M)) (i : ι)
    {C : ℝ} (hC : ∀ a b, R a b = true → dist (z a) (z b) ≤ C) :
    dist (partAvgBool R z i) (z i) ≤ C := by
  set blk := Finset.univ.filter (fun j ↦ R i j = true)
  have hne : (blk.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.Nonempty.card_ne_zero
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hR.1 i⟩⟩
  have hpos : 0 < (blk.card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) hne.symm
  have hdiff : partAvgBool R z i - z i = (blk.card : ℝ)⁻¹ • ∑ j ∈ blk, (z j - z i) := by
    dsimp only [partAvgBool]
    rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub,
      smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le)]
  calc (blk.card : ℝ)⁻¹ * ‖∑ j ∈ blk, (z j - z i)‖
      ≤ (blk.card : ℝ)⁻¹ * ∑ j ∈ blk, ‖z j - z i‖ := by gcongr; exact norm_sum_le _ _
    _ ≤ (blk.card : ℝ)⁻¹ * ∑ _j ∈ blk, C := by
        gcongr with j hj
        simpa [dist_eq_norm] using hC j i (hR.2.1 i j (Finset.mem_filter.1 hj).2)
    _ = C := by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

private def diagGapBool {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) : ℝ :=
  @Finset.sup' ℝ _ Real.instSemilatticeSup (Finset.univ : Finset (ι × ι))
    ⟨(Classical.arbitrary ι, Classical.arbitrary ι), Finset.mem_univ _⟩
    (fun p : ι × ι ↦ if R p.1 p.2 = true then dist (z p.1) (z p.2) else 0)

private lemma dist_le_diagGapBool {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) {a b : ι} (hab : R a b = true) :
    dist (z a) (z b) ≤ diagGapBool R z := by
  dsimp only [diagGapBool]
  have hle : (if R a b = true then dist (z a) (z b) else 0) ≤
      Finset.univ.sup' ⟨(Classical.arbitrary ι, Classical.arbitrary ι), Finset.mem_univ _⟩
        (fun p : ι × ι ↦ if R p.1 p.2 = true then dist (z p.1) (z p.2) else 0) := by
    convert Finset.le_sup' (s := (Finset.univ : Finset (ι × ι)))
      (fun p : ι × ι ↦ if R p.1 p.2 = true then dist (z p.1) (z p.2) else 0)
      (Finset.mem_univ (a, b))
  simpa only [hab, ↓reduceIte] using hle

private lemma diagGapBool_le {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ a b, R a b = true → dist (z a) (z b) ≤ C) : diagGapBool R z ≤ C := by
  dsimp only [diagGapBool]
  refine Finset.sup'_le _ _ ?_
  rintro ⟨x, y⟩ _; split_ifs with hxy
  exacts [hC x y hxy, hC0]

private def sepGapBool {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) : ℝ :=
  @Finset.inf' ℝ _ Real.instSemilatticeInf (Finset.univ : Finset (ι × ι))
    ⟨(Classical.arbitrary ι, Classical.arbitrary ι), Finset.mem_univ _⟩
    (fun p : ι × ι ↦ if R p.1 p.2 = false then dist (z p.1) (z p.2) else 1)

private lemma sepGapBool_le_dist {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) {a b : ι} (hab : R a b = false) :
    sepGapBool R z ≤ dist (z a) (z b) := by
  dsimp only [sepGapBool]
  have hle : Finset.univ.inf' ⟨(Classical.arbitrary ι, Classical.arbitrary ι), Finset.mem_univ _⟩
        (fun p : ι × ι ↦ if R p.1 p.2 = false then dist (z p.1) (z p.2) else 1) ≤
      (if R a b = false then dist (z a) (z b) else 1) := by
    convert Finset.inf'_le (s := (Finset.univ : Finset (ι × ι)))
      (fun p : ι × ι ↦ if R p.1 p.2 = false then dist (z p.1) (z p.2) else 1)
      (Finset.mem_univ (a, b))
  simpa only [hab, ↓reduceIte] using hle

private lemma le_sepGapBool {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) {C : ℝ} (hC1 : C ≤ 1)
    (hC : ∀ a b, R a b = false → C ≤ dist (z a) (z b)) : C ≤ sepGapBool R z := by
  dsimp only [sepGapBool]
  refine Finset.le_inf' _ _ ?_
  rintro ⟨x, y⟩ _; split_ifs with hxy
  exacts [hC x y hxy, hC1]

private def partWeightBool {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (ε δ : ℝ) (R : ι → ι → Bool) (z : ι → EuclideanSpace ℝ (Fin M)) : ℝ :=
  max 0 (min (ε - diagGapBool R z) (sepGapBool R z - δ))

private lemma continuous_partWeightBool {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ}
    (ε δ : ℝ) (R : ι → ι → Bool) : Continuous (partWeightBool ε δ R (M := M)) := by
  have hd : Continuous (diagGapBool R (M := M)) :=
    continuous_sup'_finset _ _ _ fun p _ ↦ by
      by_cases hp : R p.1 p.2 = true
      · simp only [hp, ↓reduceIte]; exact (continuous_apply p.1).dist (continuous_apply p.2)
      · simp only [hp]; exact continuous_const
  have hs : Continuous (sepGapBool R (M := M)) :=
    continuous_inf'_finset _ _ _ fun p _ ↦ by
      by_cases hp : R p.1 p.2 = false
      · simp only [hp, ↓reduceIte]; exact (continuous_apply p.1).dist (continuous_apply p.2)
      · simp only [hp]; exact continuous_const
  exact continuous_const.max ((continuous_const.sub hd).min (hs.sub continuous_const))

private lemma chain_dist_le {ι : Type*} {M : ℕ} (z : ι → EuclideanSpace ℝ (Fin M)) (T : ℝ)
    {n : ℕ} (f : Fin (n + 1) → ι)
    (hchain : ∀ k : Fin n, dist (z (f k.castSucc)) (z (f k.succ)) ≤ T) :
    dist (z (f 0)) (z (f ⟨n, Nat.lt_succ_self n⟩)) ≤ (n : ℝ) * T := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j ↦ f j.castSucc) fun k ↦ hchain k.castSucc
    have htri := dist_triangle (z (f 0)) (z (f ⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩))
      (z (f ⟨m + 1, Nat.lt_succ_self _⟩))
    calc dist (z (f 0)) (z (f ⟨m + 1, Nat.lt_succ_self _⟩))
        ≤ (m : ℝ) * T + T := htri.trans (add_le_add hm (hchain ⟨m, Nat.lt_succ_self m⟩))
      _ = ((m + 1 : ℕ) : ℝ) * T := by push_cast; ring

private def graphSetoid {ι : Type*} {M : ℕ} (z : ι → EuclideanSpace ℝ (Fin M)) (T : ℝ) :
    Setoid ι :=
  Relation.EqvGen.setoid (fun a b ↦ dist (z a) (z b) ≤ T)

private lemma graphSetoid_dist_le {ι : Type*} [Fintype ι] {M : ℕ}
    (z : ι → EuclideanSpace ℝ (Fin M)) (T : ℝ) (hT : 0 ≤ T) {a b : ι}
    (h : (graphSetoid z T).r a b) : dist (z a) (z b) ≤ (Fintype.card ι : ℝ) * T := by
  let S : Set ι := {x | ∃ n : ℕ, n < Fintype.card ι ∧
    ∃ f : Fin (n + 1) → ι, f 0 = a ∧ f ⟨n, Nat.lt_succ_self n⟩ = x ∧
      (∀ k : Fin n, dist (z (f k.castSucc)) (z (f k.succ)) ≤ T) ∧ Function.Injective f}
  have hmem_a : a ∈ S := ⟨0, Fintype.card_pos_iff.2 ⟨a⟩, fun _ ↦ a, rfl, rfl, fun k ↦ k.elim0,
    fun i j _ ↦ Fin.ext (by omega)⟩
  have hstep : ∀ x ∈ S, ∀ y, dist (z x) (z y) ≤ T → y ∈ S := by
    rintro x ⟨n, hn, f, hf0, hfn, hchain, hinj⟩ y hxy
    by_cases hy : ∃ k : Fin (n + 1), f k = y
    · obtain ⟨k, rfl⟩ := hy
      refine ⟨k.1, lt_of_le_of_lt (Nat.le_of_lt_succ k.2) hn, fun j ↦ f ⟨j.1, by omega⟩, hf0, rfl,
        fun j ↦ hchain ⟨j.1, by omega⟩, fun i j hij ↦ ?_⟩
      have := hinj hij; ext; simp_all [Fin.ext_iff]
    · let f' : Fin (n + 2) → ι := Fin.snoc f y
      have hinj' : Function.Injective f' := by
        intro i j hij
        refine Fin.lastCases (fun j ↦ Fin.lastCases (fun _ ↦ rfl) (fun j₀ hij₀ ↦
          absurd ⟨j₀, by simpa [f'] using hij₀.symm⟩ hy) j)
          (fun i₀ ↦ Fin.lastCases (fun hij₀ ↦ absurd ⟨i₀, by simpa [f'] using hij₀⟩ hy)
            (fun j₀ hij₀ ↦ congrArg Fin.castSucc (hinj (by simpa [f'] using hij₀)))) i j hij
      have hn' : n + 1 < Fintype.card ι := by
        have hle := Fintype.card_le_of_injective f' hinj'
        rw [Fintype.card_fin] at hle; omega
      refine ⟨n + 1, hn', f', by simp [f', hf0], ?_, fun k ↦ ?_, hinj'⟩
      · exact Fin.snoc_last (n := n + 1) (α := fun _ ↦ ι) y f
      by_cases hk : k.1 < n
      · let j : Fin n := ⟨k.1, hk⟩
        have hc1 : k.castSucc = j.castSucc.castSucc := rfl
        have hc2 : k.succ = j.succ.castSucc := by ext; simp [j]
        rw [hc1, hc2]; dsimp only [f']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hchain j
      · have hkn : k.1 = n := by omega
        have hc1 : k.castSucc = (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).castSucc := by
          ext; simpa using hkn
        have hc2 : k.succ = Fin.last (n + 1) := by ext; simp [hkn]
        rw [hc1, hc2]; dsimp only [f']
        rw [Fin.snoc_castSucc, Fin.snoc_last, hfn]; exact hxy
  have hS_closed : ∀ x y, Relation.EqvGen (fun u v ↦ dist (z u) (z v) ≤ T) x y →
      (x ∈ S ↔ y ∈ S) := by
    intro x y hxy; induction hxy with
    | rel u v huv => exact ⟨fun hu ↦ hstep u hu v huv, fun hv ↦ hstep v hv u (by rwa [dist_comm])⟩
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  obtain ⟨n, hn, f, hf0, hfn, hchain, -⟩ := (hS_closed a b h).1 hmem_a
  calc dist (z a) (z b) = dist (z (f 0)) (z (f ⟨n, Nat.lt_succ_self n⟩)) := by rw [hf0, hfn]
    _ ≤ (n : ℝ) * T := chain_dist_le z T f hchain
    _ ≤ (Fintype.card ι : ℝ) * T := mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hT

/-- Convex-averaged stratified diagonal retraction `Ψ_ε` on `(ι → EuclideanSpace ℝ (Fin M))`. -/
private lemma exists_stratified_diagonal_retraction {ι : Type*} [_root_.Finite ι] {M : ℕ}
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ Ψ : C(ι → EuclideanSpace ℝ (Fin M), ι → EuclideanSpace ℝ (Fin M)),
      (∀ z i, dist (Ψ z i) (z i) ≤ ε) ∧
      (∀ z i j, dist (z i) (z j) < δ → Ψ z i = Ψ z j) ∧
      (∀ v : EuclideanSpace ℝ (Fin M), Ψ (fun _ ↦ v) = fun _ ↦ v) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hI : Nonempty ι
  · let N : ℕ := Fintype.card ι; have hN : 0 < N := Fintype.card_pos
    let ε' : ℝ := min ε 1; have hε' : 0 < ε' := lt_min hε zero_lt_one
    let L : ℕ := 2 * (N + 1); have hL_gt1 : 1 < L := by omega
    have hL_pos : (0 : ℝ) < L := by positivity
    let δ : ℝ := ε' / (L : ℝ) ^ N; have hδ : 0 < δ := div_pos hε' (pow_pos hL_pos N)
    let equivSet : Finset (ι → ι → Bool) := Finset.univ.filter IsBoolEquiv
    let totalW : (ι → EuclideanSpace ℝ (Fin M)) → ℝ := fun z ↦
      ∑ R ∈ equivSet, partWeightBool ε' δ R z
    have htotalW_pos (z : ι → EuclideanSpace ℝ (Fin M)) : 0 < totalW z := by
      let T : ℕ → ℝ := fun k ↦ (L : ℝ) ^ k * δ
      let P : ℕ → Setoid ι := fun k ↦ graphSetoid z (T k)
      have hP_mono {a b : ℕ} (hab : a ≤ b) {x y : ι} (h : (P a).r x y) : (P b).r x y := by
        change Relation.EqvGen _ x y at h ⊢
        induction h with
        | rel u v huv => exact Relation.EqvGen.rel u v (huv.trans (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by exact_mod_cast hL_gt1.le) hab) hδ.le))
        | refl x => exact Relation.EqvGen.refl x
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      let b : Fin (N + 1) → ℕ := fun k ↦ Fintype.card (Quotient (P k.1))
      have hb_anti (k : Fin N) : b k.succ ≤ b k.castSucc :=
        Fintype.card_le_of_surjective (Quotient.lift (fun x ↦ Quotient.mk (P k.succ.1) x)
          fun _ _ h ↦ Quotient.sound (hP_mono (Nat.le_succ _) h)) fun q ↦
            Quotient.inductionOn q fun x ↦ ⟨Quotient.mk _ x, rfl⟩
      have hex_eq : ∃ k : Fin N, b k.castSucc = b k.succ := by
        by_contra hlt; push Not at hlt
        have hstrict : ∀ k : Fin N, b k.succ + 1 ≤ b k.castSucc := fun k ↦
          Nat.succ_le_of_lt (lt_of_le_of_ne (hb_anti k) (Ne.symm (hlt k)))
        have hdrop : ∀ m : ℕ, m ≤ N → b ⟨N, Nat.lt_succ_self N⟩ + m ≤
            b ⟨N - m, by omega⟩ := fun m hm ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            have h1 := hstrict ⟨N - (m + 1), by omega⟩
            have h2 := ih (by omega)
            have heq1 : (⟨N - (m + 1), by omega⟩ : Fin N).succ = ⟨N - m, by omega⟩ := by
              ext; simp; omega
            have heq2 : (⟨N - (m + 1), by omega⟩ : Fin N).castSucc = ⟨N - (m + 1), by omega⟩ := rfl
            rw [heq1, heq2] at h1; omega
        have hcontr := hdrop N le_rfl; simp only [Nat.sub_self] at hcontr
        have hb1 : 1 ≤ b ⟨N, Nat.lt_succ_self N⟩ :=
          @Fintype.card_pos _ _ ⟨Quotient.mk _ hI.some⟩
        have hbN : b ⟨0, Nat.succ_pos N⟩ ≤ N :=
          Fintype.card_le_of_surjective (Quotient.mk (P 0)) Quotient.exists_rep
        omega
      obtain ⟨k, hk⟩ := hex_eq
      have hP_eq : P k.castSucc.1 = P k.succ.1 := by
        ext x y; refine ⟨fun h ↦ hP_mono (Nat.le_succ _) h, fun h ↦ ?_⟩
        let f : Quotient (P k.castSucc.1) → Quotient (P k.succ.1) :=
          Quotient.lift (fun a ↦ Quotient.mk (P k.succ.1) a) fun _ _ hac ↦
            Quotient.sound (hP_mono (Nat.le_succ _) hac)
        have hbij := (Fintype.bijective_iff_surjective_and_card f).2
          ⟨fun q ↦ Quotient.inductionOn q fun a ↦ ⟨Quotient.mk _ a, rfl⟩, hk⟩
        exact Quotient.exact (hbij.1 (Quotient.sound h))
      let Rk : ι → ι → Bool := fun x y ↦ decide ((P k.castSucc.1).r x y)
      have hRk_mem : Rk ∈ equivSet := by
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ⟨fun a ↦ ?_, fun a c h ↦ ?_,
          fun a c d h1 h2 ↦ ?_⟩⟩
        · simp [Rk]
        · simp only [Rk, decide_eq_true_eq] at h ⊢; exact (P k.castSucc.1).symm h
        · simp only [Rk, decide_eq_true_eq] at h1 h2 ⊢; exact (P k.castSucc.1).trans h1 h2
      have hdiag : diagGapBool Rk z < ε' := by
        have hgap : diagGapBool Rk z ≤ (N : ℝ) * T k.1 :=
          diagGapBool_le Rk z (mul_nonneg (Nat.cast_nonneg N)
            (mul_nonneg (pow_nonneg hL_pos.le _) hδ.le)) fun x y hxy ↦
              graphSetoid_dist_le z (T k.1) (mul_nonneg (pow_nonneg hL_pos.le _) hδ.le)
                (of_decide_eq_true hxy)
        refine hgap.trans_lt ?_
        have hTN : T (k.1 + 1) ≤ ε' := by
          dsimp only [T, δ]
          have h1 : (L : ℝ) ^ (k.1 + 1) ≤ (L : ℝ) ^ N :=
            pow_le_pow_right₀ (by exact_mod_cast hL_gt1.le) k.2
          calc (L : ℝ) ^ (k.1 + 1) * (ε' / (L : ℝ) ^ N)
              ≤ (L : ℝ) ^ N * (ε' / (L : ℝ) ^ N) := by gcongr
            _ = ε' := mul_div_cancel₀ _ (pow_pos hL_pos N).ne'
        have hNL : (N : ℝ) * T k.1 < T (k.1 + 1) := by
          dsimp only [T]; rw [pow_succ']
          have hNL' : (N : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : N < L)
          nlinarith [mul_pos (pow_pos hL_pos k.1) hδ]
        exact hNL.trans_le hTN
      have hsep : δ < sepGapBool Rk z := by
        have hTN1 : T (k.1 + 1) ≤ 1 := by
          dsimp only [T, δ]
          have h1 : (L : ℝ) ^ (k.1 + 1) ≤ (L : ℝ) ^ N :=
            pow_le_pow_right₀ (by exact_mod_cast hL_gt1.le) k.2
          calc (L : ℝ) ^ (k.1 + 1) * (ε' / (L : ℝ) ^ N)
              ≤ (L : ℝ) ^ N * (ε' / (L : ℝ) ^ N) := by gcongr
            _ = ε' := mul_div_cancel₀ _ (pow_pos hL_pos N).ne'
            _ ≤ 1 := min_le_right _ _
        have hle_sep : T (k.1 + 1) ≤ sepGapBool Rk z := by
          refine le_sepGapBool Rk z hTN1 fun x y hfalse ↦ ?_
          have hnot : ¬ (P k.succ.1).r x y := by rw [← hP_eq]; simpa [Rk] using hfalse
          by_contra hlt; push Not at hlt
          exact hnot (Relation.EqvGen.rel x y hlt.le)
        have hpow : (1 : ℝ) < (L : ℝ) ^ (k.1 + 1) :=
          one_lt_pow₀ (by exact_mod_cast hL_gt1) (Nat.succ_ne_zero k.1)
        have hδ_lt : δ < T (k.1 + 1) := by
          dsimp only [T]; linarith [mul_lt_mul_of_pos_right hpow hδ]
        exact hδ_lt.trans_le hle_sep
      exact Finset.sum_pos' (fun R _ ↦ le_max_left _ _)
        ⟨Rk, hRk_mem, lt_max_of_lt_right (lt_min (sub_pos.2 hdiag) (sub_pos.2 hsep))⟩
    let Ψfun : (ι → EuclideanSpace ℝ (Fin M)) → (ι → EuclideanSpace ℝ (Fin M)) := fun z i ↦
      (totalW z)⁻¹ • ∑ R ∈ equivSet, partWeightBool ε' δ R z • partAvgBool R z i
    have hΨ_cont : Continuous Ψfun := by
      refine continuous_pi fun i ↦ ?_
      have hcont_tot : Continuous totalW :=
        continuous_sum_finset equivSet _ fun R _ ↦ continuous_partWeightBool ε' δ R
      refine (hcont_tot.inv₀ fun z ↦ (htotalW_pos z).ne').smul
        (continuous_sum_finset equivSet (fun R z ↦ partWeightBool ε' δ R z • partAvgBool R z i)
          fun R _ ↦ (continuous_partWeightBool ε' δ R).smul ?_)
      refine (continuous_const : Continuous
          fun _ : ι → EuclideanSpace ℝ (Fin M) ↦
            (((Finset.univ.filter (fun j ↦ R i j = true)).card : ℝ)⁻¹)).smul
        (continuous_sum_finset (Finset.univ.filter (fun j ↦ R i j = true))
          (fun (j : ι) (w : ι → EuclideanSpace ℝ (Fin M)) ↦ w j) ?_)
      intro j _
      exact continuous_apply j
    refine ⟨δ, hδ, ⟨Ψfun, hΨ_cont⟩, fun z i ↦ ?_, fun z i j hij ↦ ?_, fun v ↦ ?_⟩
    · have htot := htotalW_pos z
      have hdiff : Ψfun z i - z i =
          (totalW z)⁻¹ • ∑ R ∈ equivSet, partWeightBool ε' δ R z • (partAvgBool R z i - z i) := by
        dsimp only [Ψfun]
        have hsum_z : ∑ R ∈ equivSet, partWeightBool ε' δ R z • z i = totalW z • z i := by
          rw [← Finset.sum_smul]
        simp only [smul_sub, Finset.sum_sub_distrib, hsum_z, inv_smul_smul₀ htot.ne']
      change dist (Ψfun z i) (z i) ≤ ε
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 htot.le)]
      calc (totalW z)⁻¹ * ‖∑ R ∈ equivSet, partWeightBool ε' δ R z • (partAvgBool R z i - z i)‖
          ≤ (totalW z)⁻¹ * ∑ R ∈ equivSet, ‖partWeightBool ε' δ R z • (partAvgBool R z i - z i)‖ :=
            by gcongr; exact norm_sum_le _ _
        _ ≤ (totalW z)⁻¹ * ∑ R ∈ equivSet, partWeightBool ε' δ R z * ε' := by
            gcongr with R hR
            have hR_eq : IsBoolEquiv R := (Finset.mem_filter.1 hR).2
            have hw_nn : 0 ≤ partWeightBool ε' δ R z := le_max_left _ _
            rw [norm_smul, Real.norm_of_nonneg hw_nn]
            by_cases hw : partWeightBool ε' δ R z = 0
            · simp [hw]
            · have hw_pos : 0 < partWeightBool ε' δ R z := lt_of_le_of_ne hw_nn (Ne.symm hw)
              have hmin := (lt_max_iff.1 hw_pos).resolve_left (lt_irrefl 0)
              have hgap : diagGapBool R z < ε' := by linarith [(lt_min_iff.1 hmin).1]
              have havg : ‖partAvgBool R z i - z i‖ ≤ ε' := by
                simpa [dist_eq_norm] using dist_partAvgBool_le hR_eq z i fun a c hac ↦
                  (dist_le_diagGapBool R z hac).trans hgap.le
              exact mul_le_mul_of_nonneg_left havg hw_nn
        _ = ε' := by rw [← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ htot.ne', one_mul]
        _ ≤ ε := min_le_left _ _
    · change Ψfun z i = Ψfun z j; dsimp only [Ψfun]; congr 1
      refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hR_eq : IsBoolEquiv R := (Finset.mem_filter.1 hR).2
      by_cases hw : partWeightBool ε' δ R z = 0
      · simp [hw]
      · have hw_pos : 0 < partWeightBool ε' δ R z := lt_of_le_of_ne (le_max_left _ _) (Ne.symm hw)
        have hmin := (lt_max_iff.1 hw_pos).resolve_left (lt_irrefl 0)
        have hsep : δ < sepGapBool R z := by linarith [(lt_min_iff.1 hmin).2]
        have hRij : R i j = true := by
          cases hbool : R i j
          · exfalso; have hle := sepGapBool_le_dist R z hbool; linarith
          · rfl
        rw [partAvgBool_eq_of_rel hR_eq z hRij]
    · funext i; change Ψfun (fun _ ↦ v) i = v; dsimp only [Ψfun]
      have htot := htotalW_pos (fun _ ↦ v)
      have hsum : ∑ R ∈ equivSet, partWeightBool ε' δ R (fun _ ↦ v) • partAvgBool R (fun _ ↦ v) i =
          totalW (fun _ ↦ v) • v := by
        trans ∑ R ∈ equivSet, partWeightBool ε' δ R (fun _ ↦ v) • v
        · exact Finset.sum_congr rfl fun R hR ↦ by
            rw [partAvgBool_const (Finset.mem_filter.1 hR).2 v i]
        · rw [← Finset.sum_smul]
      rw [hsum, inv_smul_smul₀ htot.ne']
  · refine ⟨1, zero_lt_one, ContinuousMap.id _, fun _ i ↦ (hI ⟨i⟩).elim,
      fun _ i ↦ (hI ⟨i⟩).elim, fun _ ↦ funext fun i ↦ (hI ⟨i⟩).elim⟩

end StratifiedDiagonalRetraction

/-! ### 2. Uniform Open-Ball Coherent Perturbations into CW Complexes -/

section OpenBallPerturbation

/-- **Open-ball coherent perturbation into a CW complex**: given a compact metric space `(X, x₀)`,
a CW complex `C` in a Hausdorff space `Z` with basepoint `y₀ : C`, and a finite family of pointed
maps `a : ι → BasedMap X C x₀ y₀` with weights `u : ι → ℤ` whose ensemble is pointwise `r`-coherent
to zero, there exist a positive radius `ρ > 0` and pointed-homotopic maps
`a' : ι → BasedMap X C x₀ y₀` whose ensemble vanishes on `{x₀} ∪ ⋃ x ∈ S, Metric.ball x ρ` for
every finite subset `S ⊆ X` with `S.ncard ≤ r`. -/
theorem exists_openBall_coherent_perturbation_cwSet
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (x₀ : X)
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] (C : Set Z) [Topology.CWComplex C] (y₀ : C)
    {ι : Type*} [_root_.Finite ι] (u : ι → ℤ) (a : ι → BasedMap X C x₀ y₀) {r : ℕ}
    (hA : IsCoherentZero r (let _ := Fintype.ofFinite ι; ∑ i : ι, u i • singleMap (a i))) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (a' : ι → BasedMap X C x₀ y₀),
      (∀ i : ι, (a i).1.HomotopicRel (a' i).1 {x₀}) ∧
      ∀ (S : Set X), S.Finite → S.ncard ≤ r →
        restrictEnsemble (Set.mem_union_left _ (Set.mem_singleton x₀) :
            x₀ ∈ {x₀} ∪ ⋃ x ∈ S, Metric.ball x ρ)
          (let _ := Fintype.ofFinite ι; ∑ i : ι, u i • singleMap (a' i)) = 0 := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let K : Set Z := {y₀.1} ∪ ⋃ i : ι, range (fun x : X ↦ ((a i).1 x).1)
  have hK_cpt : IsCompact K := isCompact_singleton.union
    (isCompact_iUnion fun i ↦ isCompact_range (continuous_subtype_val.comp (a i).1.continuous))
  have hKC : K ⊆ C := union_subset (singleton_subset_iff.2 y₀.2)
    (iUnion_subset fun i ↦ by rintro _ ⟨x, rfl⟩; exact ((a i).1 x).2)
  obtain ⟨E, hE_fin, hKE⟩ := Topology.CWComplex.exists_finite_subcomplex_of_isCompact hK_cpt hKC
  let _ : Topology.CWComplex.Finite (E : Set Z) := hE_fin
  have hE_cpt : IsCompact (E : Set Z) := Topology.CWComplex.isCompact_of_finite
  have : CompactSpace (E : Set Z) := isCompact_iff_compactSpace.1 hE_cpt
  let y₀E : (E : Set Z) := ⟨y₀.1, hKE (Or.inl rfl)⟩
  have : Nonempty (E : Set Z) := ⟨y₀E⟩
  obtain ⟨M, emb, O, ret, hemb, hO, hsub, hret⟩ :=
    (hasEuclideanNeighborhoodRetract_def _).1
      (hasEuclideanNeighborhoodRetract_of_finite_cwComplex (E : Set Z))
  have hrad_ex : ∀ e : (E : Set Z), ∃ rad > 0, ball (emb e) rad ⊆ O := fun e ↦
    Metric.isOpen_iff.1 hO (emb e) (hsub ⟨e, rfl⟩)
  choose rad hrad_pos hrad_sub using hrad_ex
  obtain ⟨Fcov, hFcov⟩ := isCompact_univ.elim_finite_subcover
    (fun e : (E : Set Z) ↦ emb ⁻¹' ball (emb e) (rad e / 2))
    (fun e ↦ isOpen_ball.preimage hemb.continuous)
    (fun e _ ↦ mem_iUnion.2 ⟨e, mem_ball_self (half_pos (hrad_pos e))⟩)
  have hFcov_ne : Fcov.Nonempty := by
    obtain ⟨e, he⟩ := mem_iUnion₂.1 (hFcov (mem_univ y₀E)); exact ⟨e, he.1⟩
  let ε : ℝ := Fcov.inf' hFcov_ne (fun e ↦ rad e / 4)
  have hε : 0 < ε := (Finset.lt_inf'_iff hFcov_ne).2 fun e _ ↦ by linarith [hrad_pos e]
  have hball_O (e : (E : Set Z)) {w : EuclideanSpace ℝ (Fin M)} (hw : dist w (emb e) ≤ ε) :
      w ∈ O := by
    obtain ⟨e₀, he₀_mem, he₀_dist⟩ := mem_iUnion₂.1 (hFcov (mem_univ e))
    have hε_le : ε ≤ rad e₀ / 4 := Finset.inf'_le (fun q ↦ rad q / 4) he₀_mem
    refine hrad_sub e₀ (mem_ball.2 ?_)
    have hd : dist (emb e) (emb e₀) < rad e₀ / 2 := he₀_dist
    linarith [dist_triangle w (emb e) (emb e₀)]
  obtain ⟨δ, hδ, Ψ, hΨ_dist, hΨ_eq, hΨ_const⟩ := exists_stratified_diagonal_retraction (ι := ι) hε
  let aE : ι → C(X, (E : Set Z)) := fun i ↦
    ⟨fun x ↦ ⟨((a i).1 x).1, hKE (Or.inr (mem_iUnion.2 ⟨i, x, rfl⟩))⟩,
      (continuous_subtype_val.comp (a i).1.continuous).subtype_mk _⟩
  let zMap : C(X, ι → EuclideanSpace ℝ (Fin M)) :=
    ⟨fun x i ↦ emb (aE i x), continuous_pi fun i ↦ hemb.continuous.comp (aE i).continuous⟩
  obtain ⟨ρ, hρ, huc⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous zMap.continuous) (δ / 2) (half_pos hδ)
  have hz_x₀ : zMap x₀ = fun _ ↦ emb y₀E := by
    funext i
    have hpt : aE i x₀ = y₀E :=
      Subtype.ext (congrArg (fun p : C ↦ p.1) (a i).2)
    change emb (aE i x₀) = emb y₀E
    rw [hpt]
  let incEC : C((E : Set Z), C) :=
    ⟨fun e ↦ ⟨e.1, E.subset_complex e.2⟩, continuous_subtype_val.subtype_mk _⟩
  let homFun (i : ι) (p : unitInterval × X) : O :=
    ⟨(1 - (p.1 : ℝ)) • zMap p.2 i + (p.1 : ℝ) • Ψ (zMap p.2) i, by
      refine hball_O (aE i p.2) ?_
      have hd : (1 - (p.1 : ℝ)) • zMap p.2 i + (p.1 : ℝ) • Ψ (zMap p.2) i - zMap p.2 i =
          (p.1 : ℝ) • (Ψ (zMap p.2) i - zMap p.2 i) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      have hz_eq : zMap p.2 i = emb (aE i p.2) := rfl
      rw [dist_eq_norm, ← hz_eq, hd, norm_smul, Real.norm_of_nonneg p.1.2.1]
      calc (p.1 : ℝ) * ‖Ψ (zMap p.2) i - zMap p.2 i‖
          ≤ 1 * ε := mul_le_mul p.1.2.2 (by simpa [dist_eq_norm] using hΨ_dist (zMap p.2) i)
            (norm_nonneg _) zero_le_one
        _ = ε := one_mul ε⟩
  have hhom_cont (i : ι) : Continuous (homFun i) := by
    have hcomp : Continuous (fun p : unitInterval × X ↦ Ψ (zMap p.2)) :=
      Ψ.continuous.comp (zMap.continuous.comp continuous_snd)
    refine (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((continuous_apply i).comp (zMap.continuous.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul
        ((continuous_apply i).comp hcomp))).subtype_mk _
  let a' : ι → BasedMap X C x₀ y₀ := fun i ↦
    ⟨incEC.comp (ret.comp ⟨fun x ↦ homFun i (1, x),
      (hhom_cont i).comp (continuous_const.prodMk continuous_id)⟩), by
      have harg : homFun i (1, x₀) = ⟨emb y₀E, hsub ⟨y₀E, rfl⟩⟩ := by
        ext1; change (1 - (1 : ℝ)) • zMap x₀ i + (1 : ℝ) • Ψ (zMap x₀) i = emb y₀E
        simp [hz_x₀, hΨ_const]
      change incEC (ret (homFun i (1, x₀))) = y₀
      rw [harg, hret y₀E]
      exact Subtype.ext rfl⟩
  refine ⟨ρ, hρ, a', fun i ↦ ?_, fun S hS_fin hS_card ↦ ?_⟩
  · refine ⟨{
      toFun := fun p ↦ incEC (ret (homFun i p))
      continuous_toFun := incEC.continuous.comp (ret.continuous.comp (hhom_cont i))
      map_zero_left := fun x ↦ by
        have harg : homFun i (0, x) = ⟨emb (aE i x), hsub ⟨aE i x, rfl⟩⟩ := by
          ext1; change (1 - (0 : ℝ)) • zMap x i + (0 : ℝ) • Ψ (zMap x) i = emb (aE i x)
          simp [zMap]
        change incEC (ret (homFun i (0, x))) = (a i).1 x
        rw [harg, hret (aE i x)]
        exact Subtype.ext rfl
      map_one_left := fun x ↦ rfl
      prop' := fun t x hx ↦ by
        have hxx : x = x₀ := mem_singleton_iff.mp hx
        subst hxx
        have harg : homFun i (t, x) = ⟨emb y₀E, hsub ⟨y₀E, rfl⟩⟩ := by
          ext1; change (1 - (t : ℝ)) • zMap x i + (t : ℝ) • Ψ (zMap x) i = emb y₀E
          simp only [hz_x₀, hΨ_const]; rw [← add_smul, sub_add_cancel, one_smul]
        change incEC (ret (homFun i (t, x))) = (a i).1 x
        rw [harg, hret y₀E]
        exact ((a i).2).symm }⟩
  · let F : Finset X := hS_fin.toFinset
    have hF_card : F.card ≤ r := by rwa [← Set.ncard_eq_toFinset_card S hS_fin]
    let T : FinPointedSet r X x₀ := FinPointedSet.ofFinset F hF_card x₀
    have hAT : restrictEnsemble T.mem_base (∑ i : ι, u i • singleMap (a i)) = 0 :=
      (isCoherentZero_iff_restrictEnsemble_eq_zero.1 hA) T
    let G : Set X := {x₀} ∪ ⋃ x ∈ S, Metric.ball x ρ
    have hx₀G : x₀ ∈ G := Or.inl rfl
    let f₁ : ι → BasedMap T C ⟨x₀, T.mem_base⟩ y₀ := fun i ↦ restrictBasedMap T.mem_base (a i)
    let f₂ : ι → BasedMap G C ⟨x₀, hx₀G⟩ y₀ := fun i ↦ restrictBasedMap hx₀G (a' i)
    have hfactor : ∀ i j : ι, f₁ i = f₁ j → f₂ i = f₂ j := by
      intro i j hf₁
      rw [restrictBasedMap_eq_iff] at hf₁ ⊢
      rintro x (rfl | hxball)
      · rw [(a' i).2, (a' j).2]
      · obtain ⟨c, hcS, hxc⟩ := mem_iUnion₂.1 hxball
        have hcT : c ∈ (T : Set X) := by
          rw [FinPointedSet.coe_ofFinset]; exact Or.inl (hS_fin.mem_toFinset.2 hcS)
        have haij : (a i).1 c = (a j).1 c := hf₁ c hcT
        have hzij : zMap c i = zMap c j := by
          change emb ⟨((a i).1 c).1, _⟩ = emb ⟨((a j).1 c).1, _⟩; simp [haij]
        have hdi : dist (zMap x i) (zMap c i) < δ / 2 :=
          (dist_pi_lt_iff (half_pos hδ)).1 (huc hxc) i
        have hdj : dist (zMap x j) (zMap c j) < δ / 2 :=
          (dist_pi_lt_iff (half_pos hδ)).1 (huc hxc) j
        have hd_lt : dist (zMap x i) (zMap x j) < δ := by
          have htri := dist_triangle_right (zMap x i) (zMap x j) (zMap c i)
          rw [hzij] at hdi; linarith [dist_triangle_right (zMap x i) (zMap x j) (zMap c j)]
        have hΨij : Ψ (zMap x) i = Ψ (zMap x) j := hΨ_eq (zMap x) i j hd_lt
        change incEC (ret (homFun i (1, x))) = incEC (ret (homFun j (1, x)))
        congr 2; ext1
        change (1 - (1 : ℝ)) • zMap x i + (1 : ℝ) • Ψ (zMap x) i =
          (1 - (1 : ℝ)) • zMap x j + (1 : ℝ) • Ψ (zMap x) j
        simp [hΨij]
    let g : BasedMap T C ⟨x₀, T.mem_base⟩ y₀ → BasedMap G C ⟨x₀, hx₀G⟩ y₀ := fun m ↦
      dite (∃ i : ι, f₁ i = m) (fun hm ↦ f₂ (Classical.choose hm))
        (fun _ ↦ constBasedMap G C ⟨x₀, hx₀G⟩ y₀)
    have hg_comp (i : ι) : g (f₁ i) = f₂ i := by
      have hex : ∃ j : ι, f₁ j = f₁ i := ⟨i, rfl⟩
      change dite (∃ j : ι, f₁ j = f₁ i) (fun hm ↦ f₂ (Classical.choose hm))
        (fun _ ↦ constBasedMap G C ⟨x₀, hx₀G⟩ y₀) = f₂ i
      rw [dite_eq_left hex]
      exact hfactor (Classical.choose hex) i (Classical.choose_spec hex)
    have hpush := congrArg (Finsupp.mapDomain.addMonoidHom g) hAT
    rw [map_zero, map_sum, map_sum] at hpush
    rw [map_sum]
    refine Eq.trans ?_ hpush
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, map_zsmul, map_zsmul, restrictEnsemble_singleMap, restrictEnsemble_singleMap,
      singleMap_def, singleMap_def, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single,
      Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, mul_one]
    congr 1
    exact (hg_comp i).symm

/-- **Open-ball coherent perturbation for spaces with CW structure on `univ`**: given a compact
metric space `(X, x₀)`, a Hausdorff space `Y` with `[Topology.CWComplex (univ : Set Y)]` and
basepoint `y₀ : Y`, and an `r`-coherent-to-zero weighted family of pointed maps
`a : ι → BasedMap X Y x₀ y₀`, there exist `ρ > 0` and pointed-homotopic maps
`a' : ι → BasedMap X Y x₀ y₀` whose ensemble vanishes on `{x₀} ∪ ⋃ x ∈ S, Metric.ball x ρ` whenever
`S.Finite` and `S.ncard ≤ r`. -/
theorem exists_openBall_coherent_perturbation
    {X : Type*} [PseudoMetricSpace X] [CompactSpace X] (x₀ : X)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [Topology.CWComplex (univ : Set Y)] (y₀ : Y)
    {ι : Type*} [_root_.Finite ι] (u : ι → ℤ) (a : ι → BasedMap X Y x₀ y₀) {r : ℕ}
    (hA : IsCoherentZero r (let _ := Fintype.ofFinite ι; ∑ i : ι, u i • singleMap (a i))) :
    ∃ (ρ : ℝ) (_ : 0 < ρ) (a' : ι → BasedMap X Y x₀ y₀),
      (∀ i : ι, (a i).1.HomotopicRel (a' i).1 {x₀}) ∧
      ∀ (S : Set X), S.Finite → S.ncard ≤ r →
        restrictEnsemble (Set.mem_union_left _ (Set.mem_singleton x₀) :
            x₀ ∈ {x₀} ∪ ⋃ x ∈ S, Metric.ball x ρ)
          (let _ := Fintype.ofFinite ι; ∑ i : ι, u i • singleMap (a' i)) = 0 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  let y₀U : (univ : Set Y) := ⟨y₀, mem_univ y₀⟩
  let toU : BasedMap Y (univ : Set Y) y₀ y₀U :=
    ⟨⟨fun y ↦ ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩, rfl⟩
  let fromU : BasedMap (univ : Set Y) Y y₀U y₀ := ⟨⟨Subtype.val, continuous_subtype_val⟩, rfl⟩
  have hA_U : IsCoherentZero r (∑ i : ι, u i • singleMap (compBasedMap toU (a i))) := by
    rw [isCoherentZero_def]
    have hpost := postcompEnsemble_mem_coherentSubgroup toU ((isCoherentZero_def _ _).1 hA)
    simpa only [map_sum, map_zsmul, postcompEnsemble_singleMap] using hpost
  obtain ⟨ρ, hρ, aU', hhomU, hcohU⟩ := exists_openBall_coherent_perturbation_cwSet x₀
    (univ : Set Y) y₀U u (fun i ↦ compBasedMap toU (a i)) hA_U
  refine ⟨ρ, hρ, fun i ↦ compBasedMap fromU (aU' i), fun i ↦ ?_, fun S hSf hSc ↦ ?_⟩
  · have hh := homotopicRel_compBasedMap_left fromU (hhomU i)
    have hleft : compBasedMap fromU (compBasedMap toU (a i)) = a i := by
      apply Subtype.ext; apply ContinuousMap.ext; intro x
      rw [compBasedMap_apply, compBasedMap_apply]; rfl
    rwa [hleft] at hh
  · have hzero := congrArg (postcompEnsemble fromU) (hcohU S hSf hSc)
    rw [map_zero] at hzero
    simpa only [map_sum, map_zsmul, restrictEnsemble_singleMap, postcompEnsemble_singleMap,
      restrictBasedMap_def, compBasedMap_assoc] using hzero

end OpenBallPerturbation

end Papers.arxiv_2406_02526
