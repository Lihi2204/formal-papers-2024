module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaun Fallat, Himanshu Gupta, Jephian C.-H.
   Lin, "Inverse Eigenvalue Problem for Laplacian Matrices of a Graph", arXiv:2411.00292,
   https://arxiv.org/abs/2411.00292, DOI: https://doi.org/10.1137/24m1714472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2411_00292.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Papers.arxiv_2411_00292.OrderedMultList
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Ordered Multiplicity Lists for Stars, Paths, and 4-Vertex Graphs

Formalization of the second part of Section 3 of Fallat, Gupta, and Lin (`arXiv:2411.00292`):
star spectral structure and the ordered multiplicity list characterization for $K_{1, n-1}$
(`thm:staroml`), path maximum multiplicity $M(P_n) = 1$ and ordered multiplicity lists for $P_n$,
and maximum multiplicity $M(G) = 2$ and ordered multiplicity list characterizations for the
4-vertex graphs $\mathrm{Paw}$ (`SimpleGraph.pawGraph`), $C_4$, and $K_4 - e$
(`SimpleGraph.diamondGraph`).

## Main declarations

- `starGraph_genLaplacian_eigenvalue_count`, `starGraph_genLaplacian_spectrum_structure`,
  `starGraph_genLaplacian_orderedMultList`, `isOrderedMultListRealizable_star_iff`,
  `isOrderedMultListRealizable_starGraph_iff`: star spectral structure and Theorem `thm:staroml`.
- `maxMult_pathGraph`, `isOrderedMultListRealizable_pathGraph_iff`: path maximum multiplicity and
  ordered multiplicity list characterization.
- `not_memGenLaplacian_mult_three_of_ne_top`, `maxMult_pawGraph`, `maxMult_cycleGraph_four`,
  `maxMult_k4MinusEdge`, `isOrderedMultListRealizable_pawGraph_iff`,
  `isOrderedMultListRealizable_cycleGraph_four_iff`,
  `isOrderedMultListRealizable_k4MinusEdge_iff`: 4-vertex maximum multiplicities and ordered
  multiplicity list characterizations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2411_00292

open Finset Matrix Polynomial SimpleGraph

/-! ### Private sorted-list and indexing helpers -/

section LocalHelpers

private theorem sorted_getElem_lt {s : Finset ℝ} {i j : ℕ}
    (hi : i < (s.sort (· ≤ ·)).length) (hj : j < (s.sort (· ≤ ·)).length) (hij : i < j) :
    (s.sort (· ≤ ·))[i] < (s.sort (· ≤ ·))[j] :=
  lt_of_le_of_ne (List.pairwise_iff_getElem.mp (s.pairwise_sort (· ≤ ·)) i j hi hj hij)
    (List.pairwise_iff_getElem.mp (s.sort_nodup (· ≤ ·)) i j hi hj hij)

private theorem card_filter_fin_cast {m n : ℕ} (h : m = n) (f : Fin n → ℝ) (r : ℝ) :
    (Finset.univ.filter fun j : Fin m ↦ f (Fin.cast h j) = r).card =
      (Finset.univ.filter fun i : Fin n ↦ f i = r).card := by
  subst h; rfl

end LocalHelpers

/-! ### Star spectral structure and Theorem `thm:staroml` -/

section StarOML

private def bipWeight {m : ℕ} (B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ) (i : Fin m) : ℝ :=
  -B (Sum.inl 0) (Sum.inr i)

private theorem starGraph_bipWeight_eq {n : ℕ} (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) :
    bipWeight (A.reindex (starGraphIsoCompleteBipartite n (by omega)).toEquiv
        (starGraphIsoCompleteBipartite n (by omega)).toEquiv) =
      fun i : Fin (n - 1) ↦ -A ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩ := by
  ext i
  change -A ((starGraphIsoCompleteBipartite n (by omega)).symm (Sum.inl 0))
      ((starGraphIsoCompleteBipartite n (by omega)).symm (Sum.inr i)) = _
  simp

private theorem bipStar_entries {m : ℕ} {B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ}
    (hB : MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin m)) B) :
    (∀ i, 0 < bipWeight B i) ∧ (∀ i, B (Sum.inl 0) (Sum.inr i) = -bipWeight B i) ∧
    (∀ i, B (Sum.inr i) (Sum.inl 0) = -bipWeight B i) ∧
    (∀ i, B (Sum.inr i) (Sum.inr i) = bipWeight B i) ∧
    (∀ i j, i ≠ j → B (Sum.inr i) (Sum.inr j) = 0) ∧
    (B (Sum.inl 0) (Sum.inl 0) = ∑ i, bipWeight B i) := by
  have h0i : ∀ i, B (Sum.inl 0) (Sum.inr i) = -bipWeight B i := fun i ↦ by dsimp [bipWeight]; ring
  have hi0 : ∀ i, B (Sum.inr i) (Sum.inl 0) = -bipWeight B i := fun i ↦ by
    rw [hB.isSymm.apply, h0i]
  have hij : ∀ i j, i ≠ j → B (Sum.inr i) (Sum.inr j) = 0 := fun i j hne ↦
    hB.zero_of_not_adj (fun h ↦ hne (Sum.inr.inj h)) (by simp [completeBipartiteGraph])
  refine ⟨fun i ↦ neg_pos.mpr (hB.neg_of_adj (Or.inl ⟨rfl, rfl⟩)), h0i, hi0, fun i ↦ ?_, hij, ?_⟩
  · have hrow := hB.row_sum_eq_zero (Sum.inr i)
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, hi0 i, Finset.sum_eq_single i
      (fun j _ hji ↦ hij i j hji.symm) (fun h ↦ absurd (Finset.mem_univ i) h)] at hrow
    linarith
  · have hrow := hB.row_sum_eq_zero (Sum.inl 0)
    rw [Fintype.sum_sum_type, Fin.sum_univ_one] at hrow
    simp_rw [h0i, Finset.sum_neg_distrib] at hrow
    linarith

private theorem bipStar_mulVec_iff {m : ℕ} {B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ}
    (hB : MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin m)) B)
    (μ : ℝ) (x : Fin 1 ⊕ Fin m → ℝ) :
    B *ᵥ x = μ • x ↔
      ((∑ i, bipWeight B i) * x (Sum.inl 0) - ∑ i, bipWeight B i * x (Sum.inr i) =
        μ * x (Sum.inl 0)) ∧
      ∀ i, (bipWeight B i - μ) * x (Sum.inr i) = bipWeight B i * x (Sum.inl 0) := by
  obtain ⟨_, h0i, hi0, hii, hij, h00⟩ := bipStar_entries hB
  have hrow0 : (B *ᵥ x) (Sum.inl 0) =
      (∑ i, bipWeight B i) * x (Sum.inl 0) - ∑ i, bipWeight B i * x (Sum.inr i) := by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, h00, h0i, neg_mul,
      Finset.sum_neg_distrib]
    ring
  have hrowi : ∀ i, (B *ᵥ x) (Sum.inr i) =
      -bipWeight B i * x (Sum.inl 0) + bipWeight B i * x (Sum.inr i) := fun i ↦ by
    simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, hi0]
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [hij i j hji.symm, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ i) h), hii i]
  refine ⟨fun h ↦ ⟨by simpa [hrow0] using congrFun h (Sum.inl 0), fun i ↦ by
    have hi := congrFun h (Sum.inr i)
    simp only [hrowi i, Pi.smul_apply, smul_eq_mul] at hi
    linarith⟩, fun ⟨h0, hi⟩ ↦ funext fun x ↦ by cases x with
      | inl a => rw [Subsingleton.elim a 0, hrow0, Pi.smul_apply, smul_eq_mul, h0]
      | inr i => rw [hrowi i, Pi.smul_apply, smul_eq_mul]; linarith [hi i]⟩

private theorem bipStar_eigenvalue_count {m : ℕ} {B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ}
    (hB : MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin m)) B) (μ : ℝ) :
    (μ ∈ Set.range (bipWeight B) →
      B.charpoly.roots.count μ = (Finset.univ.filter fun i ↦ bipWeight B i = μ).card - 1) ∧
    (μ ∉ Set.range (bipWeight B) → B.charpoly.roots.count μ ≤ 1) := by
  classical
  obtain ⟨hw, _, _, _, _, _⟩ := bipStar_entries hB
  have hker_iff : ∀ x, x ∈ LinearMap.ker (B - μ • (1 : Matrix _ _ ℝ)).toLin' ↔ B *ᵥ x = μ • x :=
    fun x ↦ by simp [LinearMap.mem_ker, sub_eq_zero]
  constructor
  · rintro ⟨i₀, hi₀⟩
    have hμ_pos : 0 < μ := hi₀ ▸ hw i₀
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ bipWeight B i = μ
    let sumLin : (S → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun y ↦ ∑ i : S, y i, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
    have hker_dim : Module.finrank ℝ (LinearMap.ker sumLin) = S.card - 1 := by
      have hsurj : Function.Surjective sumLin := fun r ↦ ⟨fun i ↦ if i.1 = i₀ then r else 0, by
        change ∑ i : S, (if i.1 = i₀ then r else 0) = r
        rw [Finset.sum_eq_single ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
          (fun j _ hji ↦ by simp [show j.1 ≠ i₀ from fun h ↦ hji (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp⟩
      have hnull := LinearMap.finrank_range_add_finrank_ker sumLin
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_pi, Fintype.card_coe] at hnull
      omega
    have hker_vanish : ∀ x ∈ LinearMap.ker (B - μ • (1 : Matrix _ _ ℝ)).toLin',
        x (Sum.inl 0) = 0 ∧ ∀ i, i ∉ S → x (Sum.inr i) = 0 := fun x hx ↦ by
      have hxm := (bipStar_mulVec_iff hB μ x).mp ((hker_iff x).mp hx)
      have hx0 : x (Sum.inl 0) = 0 := (mul_eq_zero.mp (by
        have h := hxm.2 i₀
        rw [hi₀, sub_self, zero_mul] at h
        exact h.symm)).resolve_left hμ_pos.ne'
      exact ⟨hx0, fun i hiS ↦ (mul_eq_zero.mp (by simpa [hx0] using hxm.2 i)).resolve_left
        (sub_ne_zero.mpr (by simpa [S] using hiS))⟩
    let e : LinearMap.ker (B - μ • (1 : Matrix _ _ ℝ)).toLin' ≃ₗ[ℝ] LinearMap.ker sumLin := {
      toFun := fun x ↦ ⟨fun i ↦ x.1 (Sum.inr i.1), by
        obtain ⟨hx0, hxout⟩ := hker_vanish x.1 x.2
        have h0 := ((bipStar_mulVec_iff hB μ x.1).mp ((hker_iff x.1).mp x.2)).1
        rw [hx0, mul_zero, mul_zero, zero_sub, neg_eq_zero,
          ← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by rw [hxout i hi, mul_zero]),
          ← Finset.sum_coe_sort S, show ∑ i : S, bipWeight B i.1 * x.1 (Sum.inr i.1) =
            μ * ∑ i : S, x.1 (Sum.inr i.1) by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [(Finset.mem_filter.mp i.2).2]] at h0
        exact (mul_eq_zero.mp h0).resolve_left hμ_pos.ne'⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨Sum.elim 0 fun i ↦ if hi : i ∈ S then y.1 ⟨i, hi⟩ else 0, by
        rw [hker_iff, bipStar_mulVec_iff hB μ]
        refine ⟨?_, fun i ↦ ?_⟩
        · simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_sub, neg_eq_zero]
          rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi]),
            ← Finset.sum_attach S, show ∑ i ∈ S.attach, bipWeight B i.1 *
              (if hi : i.1 ∈ S then y.1 ⟨i.1, hi⟩ else 0) = μ * ∑ i : S, y.1 i by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2, (Finset.mem_filter.mp i.2).2],
            show (∑ i : S, y.1 i) = 0 from y.2, mul_zero]
        · by_cases hi : i ∈ S
          · simp [hi, (Finset.mem_filter.mp hi).2]
          · simp [hi]⟩
      left_inv := fun x ↦ by
        obtain ⟨hx0, hxout⟩ := hker_vanish x.1 x.2
        apply Subtype.ext
        ext (a | i)
        · rw [Subsingleton.elim a 0, hx0]; rfl
        · by_cases hi : i ∈ S <;> simp [hi, hxout]
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp) }
    rw [count_charpoly_roots_eq_finrank_ker hB.isHermitian μ, e.finrank_eq, hker_dim]
  · intro hnot
    rw [count_charpoly_roots_eq_finrank_ker hB.isHermitian μ]
    let eval0 : LinearMap.ker (B - μ • (1 : Matrix _ _ ℝ)).toLin' →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 (Sum.inl 0), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective eval0 := (injective_iff_map_eq_zero eval0).mpr fun x hx0 ↦ by
      have hxm := (bipStar_mulVec_iff hB μ x.1).mp ((hker_iff x.1).mp x.2)
      have hx0' : x.1 (Sum.inl 0) = 0 := hx0
      apply Subtype.ext
      ext (a | i)
      · rw [Subsingleton.elim a 0]; exact hx0'
      · have hmul0 : (bipWeight B i - μ) * x.1 (Sum.inr i) = 0 := by simpa [hx0'] using hxm.2 i
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr fun h ↦ hnot ⟨i, h⟩)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)

/-- Eigenvalue multiplicity characterization for generalized Laplacians of the star graph
`SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` (`2 ≤ n`): a leaf weight `μ` appearing `c ≥ 1` times has
multiplicity `c - 1`, and any value outside the leaf weights has multiplicity at most `1`. -/
theorem starGraph_genLaplacian_eigenvalue_count {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : MemGenLaplacian (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) A) (μ : ℝ) :
    let w : Fin (n - 1) → ℝ := fun i ↦ -A ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩
    (μ ∈ Set.range w →
      A.charpoly.roots.count μ = (Finset.univ.filter fun i ↦ w i = μ).card - 1) ∧
    (μ ∉ Set.range w → A.charpoly.roots.count μ ≤ 1) := by
  simpa only [Matrix.charpoly_reindex, starGraph_bipWeight_eq hn A] using
    bipStar_eigenvalue_count (hA.reindex_iso (starGraphIsoCompleteBipartite n (by omega))) μ

private theorem bipStar_spectrum_structure {m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ}
    (hB : MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin m)) B) :
    let u : List ℝ := (Finset.univ.image (bipWeight B)).sort (· ≤ ·)
    B.charpoly.roots.count 0 = 1 ∧
    (∀ t : ℕ, (ht : t + 1 < u.length) →
      ∃! η : ℝ, u[t] < η ∧ η < u[t + 1] ∧ η ∈ B.charpoly.roots ∧
        B.charpoly.roots.count η = 1) ∧
    (∀ (hu : u ≠ []),
      ∃! η : ℝ, u.getLast hu < η ∧ η ∈ B.charpoly.roots ∧ B.charpoly.roots.count η = 1) ∧
    (∀ μ ∈ B.charpoly.roots, ∀ (hu : u ≠ []), μ ≠ 0 → μ ∉ Set.range (bipWeight B) →
      u.head hu < μ) := by
  classical
  have : NeZero m := ⟨by omega⟩
  let w := bipWeight B
  intro u
  have hu_lt : ∀ {i j : ℕ} (hi : i < u.length) (hj : j < u.length), i < j → u[i] < u[j] :=
    fun hi hj hij ↦ sorted_getElem_lt hi hj hij
  obtain ⟨hw, _, _, hii, hij, _⟩ := bipStar_entries hB
  let f : Fin m ↪ Fin 1 ⊕ Fin m := Function.Embedding.inr
  have hD_eq : B.submatrix f f = diagonal w := by
    ext i j; by_cases h : i = j <;> simp [f, hii, hij, w, h]
  have hD := hB.isHermitian.submatrix f
  have hcardB : m + 1 = Fintype.card (Fin 1 ⊕ Fin m) := by simp [Nat.add_comm]
  have hcardD : m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
  let lam : Fin (m + 1) → ℝ := fun j ↦ hB.isHermitian.eigenvalues₀ (Fin.cast hcardB j)
  let d : Fin m → ℝ := fun i ↦ hD.eigenvalues₀ (Fin.cast hcardD i)
  have hlam_anti : Antitone lam := fun _ _ hij ↦ hB.isHermitian.eigenvalues₀_antitone hij
  have hd_anti : Antitone d := fun _ _ hij ↦ hD.eigenvalues₀_antitone hij
  have hinter_hi : ∀ i : Fin m, d i ≤ lam i.castSucc := fun i ↦
    (hB.isHermitian.eigenvalues₀_submatrix_le f (Fin.cast hcardD i)).trans_eq
      (congrArg hB.isHermitian.eigenvalues₀ (Fin.ext rfl))
  have hinter_lo : ∀ i : Fin m, lam i.succ ≤ d i := fun i ↦
    (congrArg hB.isHermitian.eigenvalues₀ (Fin.ext (by simp))).trans_le
      (hB.isHermitian.eigenvalues₀_le_eigenvalues₀_submatrix f (Fin.cast hcardD i))
  have hlam_cnt : ∀ r, B.charpoly.roots.count r = (Finset.univ.filter fun j ↦ lam j = r).card :=
    fun r ↦ (count_charpoly_roots_eq_card_eigenvalues₀ hB.isHermitian r).trans
      (card_filter_fin_cast hcardB hB.isHermitian.eigenvalues₀ r).symm
  have hd_cnt : ∀ r, (Finset.univ.filter fun i ↦ d i = r).card =
      (Finset.univ.filter fun i ↦ w i = r).card := fun r ↦ by
    have hrootsD : (B.submatrix f f).charpoly.roots = Finset.univ.val.map w := by
      rw [hD_eq, Matrix.charpoly_diagonal, Polynomial.roots_prod _ _
        (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    rw [card_filter_fin_cast hcardD hD.eigenvalues₀ r,
      ← count_charpoly_roots_eq_card_eigenvalues₀ hD r, hrootsD, Multiset.count_map,
      Finset.card_def]
    congr 1
    exact Multiset.filter_congr fun _ _ ↦ eq_comm
  have hd_range : ∀ r, r ∈ Set.range d ↔ r ∈ Set.range w := fun r ↦ by
    simpa [Finset.card_pos, Finset.Nonempty] using congrArg (0 < ·) (hd_cnt r)
  have hd_pos : ∀ i : Fin m, 0 < d i := fun i ↦ by
    obtain ⟨k, hk⟩ := (hd_range (d i)).mp ⟨i, rfl⟩; exact hk ▸ hw k
  have hlam_mem : ∀ r, r ∈ B.charpoly.roots ↔ ∃ j : Fin (m + 1), lam j = r := fun r ↦ by
    rw [← Multiset.count_pos, hlam_cnt, Finset.card_pos]; simp [Finset.Nonempty]
  have hcnt0 : B.charpoly.roots.count 0 = 1 := hB.count_zero_eq_one_of_connected (by
    simpa using (starGraphIsoCompleteBipartite (m + 1) (by omega)).connected_iff.mp
      (SimpleGraph.connected_starGraph _))
  have hlam_last : lam (Fin.last m) = 0 := by
    obtain ⟨j, hj⟩ := (hlam_mem 0).mp (Multiset.count_pos.mp (by rw [hcnt0]; exact zero_lt_one))
    exact if hjl : j = Fin.last m then hjl ▸ hj else by
      have hjlt : j.val < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hjl (Fin.ext h)
      have hcast : (⟨j.val, hjlt⟩ : Fin m).castSucc = j := Fin.ext rfl
      linarith [hcast ▸ (hd_pos ⟨j.val, hjlt⟩).trans_le (hinter_hi ⟨j.val, hjlt⟩)]
  have hrun : ∀ r (hne : (Finset.univ.filter fun k : Fin m ↦ d k = r).Nonempty),
      r < lam ((Finset.univ.filter fun k : Fin m ↦ d k = r).min' hne).castSucc ∧
      lam ((Finset.univ.filter fun k : Fin m ↦ d k = r).max' hne).succ < r := fun r hne ↦ by
    set Dr := Finset.univ.filter fun k : Fin m ↦ d k = r
    set a := Dr.min' hne
    set b := Dr.max' hne
    have hda : d a = r := (Finset.mem_filter.mp (Finset.min'_mem Dr hne)).2
    have hdb : d b = r := (Finset.mem_filter.mp (Finset.max'_mem Dr hne)).2
    have hsub : (Dr.erase a).image Fin.castSucc ⊆ Finset.univ.filter fun j ↦ lam j = r := by
      intro j hj
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
      obtain ⟨hka, hkDr⟩ := Finset.mem_erase.mp hk
      have hlt : a.val < k.val := lt_of_le_of_ne (Finset.min'_le Dr k hkDr) fun h ↦
        hka (Fin.ext h.symm)
      have hdk : d k = r := (Finset.mem_filter.mp hkDr).2
      have hprev : d ⟨k.val - 1, by omega⟩ = r := le_antisymm
        ((hd_anti (show a ≤ ⟨k.val - 1, by omega⟩ from Nat.le_sub_one_of_lt hlt)).trans_eq hda)
        (hdk ▸ hd_anti (show (⟨k.val - 1, by omega⟩ : Fin m) ≤ k from Nat.sub_le k.val 1))
      have hcs : (⟨k.val - 1, by omega⟩ : Fin m).succ = k.castSucc := Fin.ext (by simp; omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_antisymm ((hcs ▸ hinter_lo ⟨k.val - 1, by omega⟩).trans_eq hprev) (hdk ▸ hinter_hi k)⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by
      rw [Finset.card_image_of_injective _ (Fin.castSucc_injective m),
        Finset.card_erase_of_mem (Finset.min'_mem Dr hne), ← hlam_cnt,
        (bipStar_eigenvalue_count hB r).1 ((hd_range r).mp ⟨a, hda⟩), hd_cnt])
    refine ⟨lt_of_le_of_ne (hda ▸ hinter_hi a) fun h ↦ ?_,
      lt_of_le_of_ne (hdb ▸ hinter_lo b) fun h ↦ ?_⟩
    · obtain ⟨_, hk, hka⟩ := Finset.mem_image.mp
        (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a.castSucc, h.symm⟩)
      exact (Finset.mem_erase.mp hk).1 (Fin.castSucc_inj.mp hka)
    · obtain ⟨k, hk, hkb⟩ := Finset.mem_image.mp
        (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ b.succ, h⟩)
      have := Finset.le_max' Dr k (Finset.mem_erase.mp hk).2
      have : k.val = b.val + 1 := congrArg Fin.val hkb
      omega
  have hu_mem : ∀ x, x ∈ u ↔ x ∈ Set.range d := fun x ↦ by
    simp only [u, Finset.mem_sort, Finset.mem_image, Finset.mem_univ, true_and]
    exact (hd_range x).symm
  have hu_gap : ∀ t (ht : t + 1 < u.length) x, u[t] < x → x < u[t + 1] → x ∉ Set.range d :=
    fun t ht x h1 h2 hx ↦ by
      obtain ⟨r, hr, hru⟩ := List.getElem_of_mem ((hu_mem x).mpr hx)
      have htr : t < r := by_contra fun hle ↦ (eq_or_lt_of_le (le_of_not_gt hle)).elim
        (fun h ↦ by subst h; linarith) fun hlt ↦ by linarith [hu_lt hr (by omega) hlt]
      have hrt : r < t + 1 := by_contra fun hge ↦ (eq_or_lt_of_le (le_of_not_gt hge)).elim
        (fun h ↦ by subst h; linarith) fun hlt ↦ by linarith [hu_lt ht hr hlt]
      omega
  have hcnt1 : ∀ r, r ∈ B.charpoly.roots → r ∉ Set.range w → B.charpoly.roots.count r = 1 :=
    fun r hm' hn' ↦ le_antisymm ((bipStar_eigenvalue_count hB r).2 hn') (Multiset.count_pos.mpr hm')
  refine ⟨hcnt0, ?_, ?_, ?_⟩
  · intro t ht
    have hne_t : (Finset.univ.filter fun i : Fin m ↦ d i = u[t]).Nonempty := by
      obtain ⟨i, hi⟩ := (hu_mem u[t]).mp (List.getElem_mem (by omega)); exact ⟨i, by simp [hi]⟩
    have hne_t1 : (Finset.univ.filter fun i : Fin m ↦ d i = u[t + 1]).Nonempty := by
      obtain ⟨i, hi⟩ := (hu_mem u[t + 1]).mp (List.getElem_mem ht); exact ⟨i, by simp [hi]⟩
    set a := (Finset.univ.filter fun i : Fin m ↦ d i = u[t]).min' hne_t
    set b := (Finset.univ.filter fun i : Fin m ↦ d i = u[t + 1]).max' hne_t1
    have hda : d a = u[t] := (Finset.mem_filter.mp (Finset.min'_mem _ hne_t)).2
    have hdb : d b = u[t + 1] := (Finset.mem_filter.mp (Finset.max'_mem _ hne_t1)).2
    have hba : b.succ = a.castSucc := by
      have hlt_ba : b.val < a.val := by_contra fun hge ↦ by
        linarith [hu_lt (by omega) ht (Nat.lt_succ_self t),
          hd_anti (show a ≤ b from le_of_not_gt hge)]
      refine Fin.ext ?_
      change b.val + 1 = a.val
      refine le_antisymm hlt_ba (by_contra fun hgt ↦ ?_)
      let k : Fin m := ⟨b.val + 1, by omega⟩
      exact hu_gap t ht (d k)
        (lt_of_le_of_ne (hda ▸ hd_anti (show k ≤ a from le_of_lt (lt_of_not_ge hgt))) fun heq ↦ by
          have : a.val ≤ k.val := Finset.min'_le _ k (by simp [heq.symm])
          dsimp [k] at this
          omega)
        (lt_of_le_of_ne (hdb ▸ hd_anti (show b ≤ k from Nat.le_succ b.val)) fun heq ↦ by
          have : k.val ≤ b.val := Finset.le_max' _ k (by simp [heq])
          dsimp [k] at this
          omega)
        ⟨k, rfl⟩
    have hη1 : u[t] < lam a.castSucc := (hrun u[t] hne_t).1
    have hη2 : lam a.castSucc < u[t + 1] := hba ▸ (hrun u[t + 1] hne_t1).2
    have hη_mem : lam a.castSucc ∈ B.charpoly.roots := (hlam_mem _).mpr ⟨a.castSucc, rfl⟩
    refine ⟨lam a.castSucc, ⟨hη1, hη2, hη_mem,
      hcnt1 _ hη_mem fun h ↦ hu_gap t ht _ hη1 hη2 ((hd_range _).mpr h)⟩, ?_⟩
    rintro η' ⟨h1, h2, hmem', _⟩
    obtain ⟨j, rfl⟩ := (hlam_mem η').mp hmem'
    rcases lt_trichotomy j.val a.val with hlt | heq | hgt
    · have : b.val + 1 = a.val := congrArg Fin.val hba
      linarith [hdb ▸ (hinter_hi b).trans (hlam_anti (show j ≤ b.castSucc from by
        change j.val ≤ b.val; omega))]
    · exact congrArg lam (Fin.ext heq)
    · linarith [(hlam_anti (show a.succ ≤ j from hgt)).trans (hinter_lo a)]
  · intro hu
    have hulen : 0 < u.length := List.length_pos_of_ne_nil hu
    have hd0 : d 0 = u.getLast hu := by
      obtain ⟨k, hk, hkd⟩ := List.getElem_of_mem ((hu_mem (d 0)).mpr ⟨0, rfl⟩)
      rw [List.getLast_eq_getElem]
      exact if hkl : k = u.length - 1 then hkd.symm.trans (by subst hkl; rfl) else by
        obtain ⟨j, hj⟩ := (hu_mem u[u.length - 1]).mp (List.getElem_mem (by omega))
        linarith [hd_anti (Fin.zero_le j), hu_lt (j := u.length - 1) hk (by omega) (by omega)]
    have hne : (Finset.univ.filter fun i : Fin m ↦ d i = u.getLast hu).Nonempty :=
      ⟨0, by simp [hd0]⟩
    have hmin0 : (Finset.univ.filter fun i : Fin m ↦ d i = u.getLast hu).min' hne = 0 :=
      le_antisymm (Finset.min'_le _ 0 (by simp [hd0])) (Fin.zero_le _)
    have hη_gt : u.getLast hu < lam 0 := by
      have h := (hrun (u.getLast hu) hne).1; rwa [hmin0, Fin.castSucc_zero] at h
    have hη_mem : lam 0 ∈ B.charpoly.roots := (hlam_mem _).mpr ⟨0, rfl⟩
    refine ⟨lam 0, ⟨hη_gt, hη_mem, hcnt1 _ hη_mem fun h ↦ by
      obtain ⟨i, hi⟩ := (hd_range _).mpr h; linarith [hd_anti (Fin.zero_le i)]⟩,
      fun η' ⟨hgt', hmem', _⟩ ↦ ?_⟩
    obtain ⟨j, rfl⟩ := (hlam_mem η').mp hmem'
    exact if hj0 : j = 0 then hj0 ▸ rfl else by
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
      let k : Fin m := ⟨j.val - 1, by omega⟩
      have hjk : k.succ = j := Fin.ext (by simp [k]; omega)
      linarith [hjk ▸ hinter_lo k, hd_anti (Fin.zero_le k)]
  · intro μ hμ_mem hu hμ0 hnot
    have hulen : 0 < u.length := List.length_pos_of_ne_nil hu
    obtain ⟨j, rfl⟩ := (hlam_mem μ).mp hμ_mem
    have hjl : j ≠ Fin.last m := fun h ↦ hμ0 (h ▸ hlam_last)
    let k : Fin m := ⟨j.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) fun h ↦ hjl (Fin.ext h)⟩
    have hdm : d ⟨m - 1, by omega⟩ = u.head hu := by
      obtain ⟨r, hr, hrd⟩ := List.getElem_of_mem ((hu_mem (d ⟨m - 1, by omega⟩)).mpr ⟨_, rfl⟩)
      rw [List.head_eq_getElem_zero]
      exact if hr0 : r = 0 then hrd.symm.trans (by subst hr0; rfl) else by
        obtain ⟨i, hi⟩ := (hu_mem u[0]).mp (List.getElem_mem (by omega))
        linarith [hd_anti (show i ≤ ⟨m - 1, by omega⟩ from Nat.le_sub_one_of_lt i.isLt),
          hu_lt (i := 0) (by omega) hr (by omega)]
    exact lt_of_le_of_ne (hdm ▸ (hd_anti (show k ≤ ⟨m - 1, by omega⟩ from
      Nat.le_sub_one_of_lt k.isLt)).trans (hinter_hi k)) fun heq ↦
        hnot ((hd_range (lam j)).mp ((hu_mem (lam j)).mp (heq ▸ List.head_mem hu)))

/-- Complete interlacing spectral structure of a generalized Laplacian
`A ∈ S_L(SimpleGraph.starGraph (⟨0, _⟩ : Fin n))` (`2 ≤ n`): `0` is simple, there is a unique
simple eigenvalue in each open interval `(u[t], u[t + 1])` and in `(u.getLast, ∞)`, and no other
eigenvalues occur outside `{0} ∪ Set.range w`. -/
theorem starGraph_genLaplacian_spectrum_structure {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : MemGenLaplacian (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) A) :
    let w : Fin (n - 1) → ℝ := fun i ↦ -A ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩
    let u : List ℝ := (Finset.univ.image w).sort (· ≤ ·)
    A.charpoly.roots.count 0 = 1 ∧
    (∀ t : ℕ, (ht : t + 1 < u.length) →
      ∃! η : ℝ, u[t] < η ∧ η < u[t + 1] ∧ η ∈ A.charpoly.roots ∧
        A.charpoly.roots.count η = 1) ∧
    (∀ (hu : u ≠ []),
      ∃! η : ℝ, u.getLast hu < η ∧ η ∈ A.charpoly.roots ∧ A.charpoly.roots.count η = 1) ∧
    (∀ μ ∈ A.charpoly.roots, ∀ (hu : u ≠ []), μ ≠ 0 → μ ∉ Set.range w → u.head hu < μ) := by
  simpa only [Matrix.charpoly_reindex, starGraph_bipWeight_eq hn A] using
    bipStar_spectrum_structure (by omega : 1 ≤ n - 1)
      (hA.reindex_iso (starGraphIsoCompleteBipartite n (by omega)))

private theorem bipStar_orderedMultList {m : ℕ} (hm : 1 ≤ m)
    {B : Matrix (Fin 1 ⊕ Fin m) (Fin 1 ⊕ Fin m) ℝ}
    (hB : MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin m)) B) :
    let u : List ℝ := (Finset.univ.image (bipWeight B)).sort (· ≤ ·)
    orderedMultList B =
      1 :: u.flatMap fun v ↦
        let c := (Finset.univ.filter fun i : Fin m ↦ bipWeight B i = v).card
        if 2 ≤ c then [c - 1, 1] else [1] := by
  classical
  intro u
  have hu_lt : ∀ {i j : ℕ} (hi : i < u.length) (hj : j < u.length), i < j → u[i] < u[j] :=
    fun hi hj hij ↦ sorted_getElem_lt hi hj hij
  obtain ⟨hw, _, _, _, _, _⟩ := bipStar_entries hB
  obtain ⟨hcnt0, hinter, htop, _⟩ := bipStar_spectrum_structure hm hB
  have hu_mem : ∀ x, x ∈ u ↔ x ∈ Set.range (bipWeight B) := fun x ↦ by
    simp [u, Finset.mem_sort, Set.mem_range]
  have hu_ne : u ≠ [] := fun h ↦ by
    have := (hu_mem (bipWeight B ⟨0, hm⟩)).mpr ⟨⟨0, hm⟩, rfl⟩
    simp [h] at this
  let η : Fin u.length → ℝ := fun t ↦
    if ht : t.val + 1 < u.length then (hinter t.val ht).choose else (htop hu_ne).choose
  have hη_spec : ∀ t : Fin u.length,
      u[t.val] < η t ∧ (∀ (ht : t.val + 1 < u.length), η t < u[t.val + 1]) ∧
        B.charpoly.roots.count (η t) = 1 := fun t ↦ by
    dsimp only [η]
    by_cases ht : t.val + 1 < u.length
    · rw [dite_eq_left ht]
      have hs := (hinter t.val ht).choose_spec.1
      exact ⟨hs.1, fun _ ↦ hs.2.1, hs.2.2.2⟩
    · rw [dite_eq_right ht]
      have hs := (htop hu_ne).choose_spec.1
      have hlast : u[t.val] = u.getLast hu_ne := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      exact ⟨hlast.symm ▸ hs.1, fun h ↦ absurd h ht, hs.2.2⟩
  let mult : ℝ → ℕ := fun v ↦ (Finset.univ.filter fun i : Fin m ↦ bipWeight B i = v).card
  let block : Fin u.length → List ℝ := fun t ↦ if 2 ≤ mult u[t.val] then [u[t.val], η t] else [η t]
  let E : List ℝ := 0 :: (List.finRange u.length).flatMap block
  have hbb : ∀ (t : Fin u.length) (x : ℝ), x ∈ block t → u[t.val] ≤ x ∧ x ≤ η t := fun t x hx ↦ by
    dsimp only [block] at hx
    split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    · exact hx.elim (fun h ↦ ⟨h.symm.le, h ▸ (hη_spec t).1.le⟩)
        fun h ↦ ⟨h ▸ (hη_spec t).1.le, h.le⟩
    · subst hx; exact ⟨(hη_spec t).1.le, le_rfl⟩
  have hfr : (List.finRange u.length).Pairwise (· < ·) :=
    List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by simpa [Fin.lt_def] using hij
  have hE_pw : E.Pairwise (· < ·) := List.pairwise_cons.mpr ⟨fun x hx ↦ by
      obtain ⟨t, _, hxt⟩ := List.mem_flatMap.mp hx
      obtain ⟨i, hi⟩ := (hu_mem u[t.val]).mp (List.getElem_mem t.isLt)
      linarith [(hbb t x hxt).1, hw i],
    List.pairwise_flatMap.mpr ⟨fun t _ ↦ by dsimp only [block]; split_ifs <;> simp [(hη_spec t).1],
      hfr.imp fun {t₁ t₂} hlt x hx y hy ↦ by
        have ht1 : t₁.val + 1 < u.length := by have : t₁.val < t₂.val := hlt; omega
        have h2 : u[t₁.val + 1] ≤ u[t₂.val] :=
          if heq : t₁.val + 1 = t₂.val then by simp [heq]
          else (hu_lt ht1 t₂.isLt (by have : t₁.val < t₂.val := hlt; omega)).le
        linarith [(hbb t₁ x hx).2, (hbb t₂ y hy).1, (hη_spec t₁).2.1 ht1]⟩⟩
  have hmap : E.map B.charpoly.roots.count =
      1 :: u.flatMap (fun v ↦ if 2 ≤ mult v then [mult v - 1, 1] else [1]) := by
    simp only [E, List.map_cons, hcnt0, List.map_flatMap]
    congr 1
    conv_rhs => rw [← List.map_getElem_finRange u, List.flatMap_map]
    refine List.flatMap_congr fun t _ ↦ ?_
    dsimp only [block]
    split_ifs
    · simp only [List.map_cons, List.map_nil,
        (bipStar_eigenvalue_count hB u[t.val]).1 ((hu_mem u[t.val]).mp (List.getElem_mem t.isLt)),
        (hη_spec t).2.2, mult]
    · simp only [List.map_cons, List.map_nil, (hη_spec t).2.2]
  have hpos : ∀ x ∈ E, 0 < B.charpoly.roots.count x := fun x hx ↦ by
    rcases List.mem_cons.mp (hmap ▸ List.mem_map_of_mem hx) with _ | htl
    · omega
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp htl
      split_ifs at hv <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hv <;> omega
  have hsum : (E.map B.charpoly.roots.count).sum = Fintype.card (Fin 1 ⊕ Fin m) := by
    have hsf : ∀ (L : List ℝ) (g : ℝ → List ℕ),
        (L.flatMap g).sum = (L.map fun x ↦ (g x).sum).sum := fun L g ↦ by
      induction L <;> simp [*]
    rw [hmap, List.sum_cons, hsf, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    congr 1
    have hcongr : u.map (fun v ↦ (if 2 ≤ mult v then [mult v - 1, 1] else [1]).sum) =
        u.map mult := List.map_congr_left fun v hv ↦ by
      obtain ⟨i, hi⟩ := (hu_mem v).mp hv
      have hpm : 1 ≤ mult v := Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      split_ifs <;> simp <;> omega
    rw [hcongr, ← List.sum_toFinset _ (Finset.sort_nodup _ (· ≤ ·)),
      show u.toFinset = Finset.univ.image (bipWeight B) by ext x; simp [u],
      ← Finset.card_eq_sum_card_image (bipWeight B) Finset.univ, Finset.card_univ, Fintype.card_fin]
  exact (orderedMultList_eq_of_sum_count hB.isHermitian hE_pw hpos hsum).trans hmap

/-- Exact formula for `orderedMultList A` of a generalized Laplacian
`A ∈ S_L(SimpleGraph.starGraph (⟨0, _⟩ : Fin n))` (`2 ≤ n`) in terms of the sorted distinct leaf
weights and their multiplicities. -/
theorem starGraph_genLaplacian_orderedMultList {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : MemGenLaplacian (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) A) :
    let w : Fin (n - 1) → ℝ := fun i ↦ -A ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩
    let u : List ℝ := (Finset.univ.image w).sort (· ≤ ·)
    orderedMultList A =
      1 :: u.flatMap fun v ↦
        let c := (Finset.univ.filter fun i : Fin (n - 1) ↦ w i = v).card
        if 2 ≤ c then [c - 1, 1] else [1] := by
  let e := starGraphIsoCompleteBipartite n (by omega)
  have hres := bipStar_orderedMultList (by omega : 1 ≤ n - 1) (hA.reindex_iso e)
  rwa [orderedMultList_eq_of_charpoly_eq (Matrix.charpoly_reindex e.toEquiv A),
    starGraph_bipWeight_eq hn A] at hres

private def starCompress : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: rest => if 2 ≤ a then (a + 1) :: starCompress rest else 1 :: starCompress (b :: rest)

private theorem starCompress_spec (t : List ℕ) (ht_ne : t ≠ [])
    (hlast : t.getLast? = some 1) (hpos : ∀ m ∈ t, 0 < m)
    (hno2 : ∀ k : ℕ, (hk : k + 1 < t.length) → 2 ≤ t[k] → t[k + 1] = 1) :
    (starCompress t).flatMap (fun c ↦ if 2 ≤ c then [c - 1, 1] else [1]) = t ∧
    (starCompress t).sum = t.sum ∧ (∀ c ∈ starCompress t, 0 < c) := by
  match t with
  | [] => exact absurd rfl ht_ne
  | [a] =>
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    simp [starCompress]
  | a :: b :: rest =>
    by_cases ha : 2 ≤ a
    · have hb : b = 1 := hno2 0 (by simp) (by simpa using ha)
      subst hb
      cases rest with
      | nil => simp [starCompress, ha, show 2 ≤ a + 1 by omega]
      | cons c rest' =>
        have hrec := starCompress_spec (c :: rest') (List.cons_ne_nil _ _) (by simpa using hlast)
          (fun m hm ↦ hpos m (List.mem_cons_of_mem a (List.mem_cons_of_mem 1 hm)))
          (fun k hk hge ↦ hno2 (k + 2) (by simpa using hk) (by simpa using hge))
        simp only [starCompress, ha, ↓reduceIte, List.flatMap_cons, List.sum_cons, List.mem_cons]
        exact ⟨by simp [show 2 ≤ a + 1 by omega, hrec.1],
          by have h := hrec.2.1; simp only [List.sum_cons] at h; omega,
          fun x hx ↦ hx.elim (fun h ↦ by omega) (hrec.2.2 x)⟩
    · have ha1 : a = 1 := by have := hpos a List.mem_cons_self; omega
      subst ha1
      have hrec := starCompress_spec (b :: rest) (List.cons_ne_nil _ _) (by simpa using hlast)
        (fun m hm ↦ hpos m (List.mem_cons_of_mem 1 hm))
        (fun k hk hge ↦ hno2 (k + 1) (by simpa using hk) (by simpa using hge))
      simp only [starCompress, show ¬(2 ≤ 1) by omega, ↓reduceIte, List.flatMap_cons,
        List.sum_cons, List.mem_cons]
      exact ⟨by simp [hrec.1], by have h := hrec.2.1; simp only [List.sum_cons] at h; omega,
        fun x hx ↦ hx.elim (fun h ↦ by omega) (hrec.2.2 x)⟩
termination_by t.length

private theorem flatMap_star_no_consec (ms : List ℕ) :
    let t := ms.flatMap fun c ↦ if 2 ≤ c then [c - 1, 1] else [1]
    ∀ k : ℕ, (hk : k + 1 < t.length) → 2 ≤ t[k] → t[k + 1] = 1 := by
  induction ms with
  | nil => simp
  | cons c rest ih =>
    by_cases hc : 2 ≤ c <;> simp only [List.flatMap_cons, hc, ↓reduceIte] <;> intro k hk hge
    · rcases k with _ | _ | k''
      · simp
      · simp at hge
      · exact ih k'' (by simpa using hk) (by simpa using hge)
    · cases k with
      | zero => simp at hge
      | succ k' => exact ih k' (by simpa using hk) (by simpa using hge)

/-- All possible ordered multiplicity lists among matrices in $\mathcal{S}_L(K_{1, n-1})$ for
`2 ≤ n` (`thm:staroml`). -/
theorem isOrderedMultListRealizable_star_iff {n : ℕ} (hn : 2 ≤ n) {l : List ℕ} :
    IsOrderedMultListRealizable (completeBipartiteGraph (Fin 1) (Fin (n - 1))) l ↔
      l.head? = some 1 ∧ l.getLast? = some 1 ∧ (∀ m ∈ l, 0 < m) ∧ l.sum = n ∧
        (∀ k : ℕ, (hk : k + 1 < l.length) → 2 ≤ l[k] → l[k + 1] = 1) := by
  classical
  rw [isOrderedMultListRealizable_iff]
  constructor
  · rintro ⟨B, hB, rfl⟩
    let ms : List ℕ := ((Finset.univ.image (bipWeight B)).sort (· ≤ ·)).map fun v ↦
      (Finset.univ.filter fun i : Fin (n - 1) ↦ bipWeight B i = v).card
    have hflat : orderedMultList B =
        1 :: ms.flatMap (fun c ↦ if 2 ≤ c then [c - 1, 1] else [1]) := by
      simpa [ms, List.flatMap_map] using bipStar_orderedMultList (by omega : 1 ≤ n - 1) hB
    have hB_conn : (completeBipartiteGraph (Fin 1) (Fin (n - 1))).Connected :=
      (starGraphIsoCompleteBipartite n (by omega)).connected_iff.mp
        (SimpleGraph.connected_starGraph _)
    refine ⟨hB.orderedMultList_head? hB_conn,
      hB.orderedMultList_getLast?_of_bipartite hB_conn
        (SimpleGraph.IsBipartite.completeBipartiteGraph _ _),
      fun _ hm ↦ orderedMultList_pos_of_mem hm,
      by rw [orderedMultList_sum_eq_card hB.isHermitian, Fintype.card_sum, Fintype.card_fin,
        Fintype.card_fin]; omega, ?_⟩
    suffices hno : ∀ k : ℕ,
        (hk : k + 1 < (1 :: ms.flatMap fun c ↦ if 2 ≤ c then [c - 1, 1] else [1]).length) →
        2 ≤ (1 :: ms.flatMap fun c ↦ if 2 ≤ c then [c - 1, 1] else [1])[k] →
        (1 :: ms.flatMap fun c ↦ if 2 ≤ c then [c - 1, 1] else [1])[k + 1] = 1 by
      simpa only [← hflat] using hno
    intro k hk hge
    cases k with
    | zero => simp at hge
    | succ k' => exact flatMap_star_no_consec ms k' (by simpa using hk) (by simpa using hge)
  · rintro ⟨hhead, hlast, hpos, hsum, hno2⟩
    cases l with
    | nil => simp at hhead
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have ht_ne : t ≠ [] := fun h ↦ by subst h; simp at hsum; omega
      obtain ⟨hcomp_flat, hcomp_sum, hcomp_pos⟩ := starCompress_spec t ht_ne
        (by rwa [List.getLast?_cons_of_ne_nil ht_ne] at hlast)
        (fun m hm ↦ hpos m (List.mem_cons_of_mem 1 hm))
        (fun k hk hge ↦ hno2 (k + 1) (by simpa using hk) (by simpa using hge))
      let ms := starCompress t
      have hcardI : Fintype.card (Σ j : Fin ms.length, Fin ms[j.val]) = n - 1 := by
        rw [Fintype.card_sigma]
        simp only [Fintype.card_fin, Fin.sum_univ_getElem, ms, hcomp_sum]
        simp only [List.sum_cons] at hsum
        omega
      let eI : (Σ j : Fin ms.length, Fin ms[j.val]) ≃ Fin (n - 1) :=
        Fintype.equivOfCardEq (by rw [hcardI, Fintype.card_fin])
      let w : Fin (n - 1) → ℝ := fun i ↦ (((eI.symm i).1.val + 1 : ℕ) : ℝ)
      let B : Matrix (Fin 1 ⊕ Fin (n - 1)) (Fin 1 ⊕ Fin (n - 1)) ℝ := Matrix.of fun x y ↦
        match x, y with
        | Sum.inl _, Sum.inl _ => ∑ i, w i
        | Sum.inl _, Sum.inr j => -w j
        | Sum.inr i, Sum.inl _ => -w i
        | Sum.inr i, Sum.inr j => if i = j then w i else 0
      have hB_symm : B.IsSymm := by
        ext (a | i) (b | j) <;> try rfl
        simp only [transpose_apply, B, Matrix.of_apply]
        by_cases h : i = j <;> simp [h, eq_comm]
      have hB : MemGenLaplacian (completeBipartiteGraph (Fin 1) (Fin (n - 1))) B :=
        memGenLaplacian_iff.mpr ⟨hB_symm,
          fun x y hxy ↦ by
            rcases x with _ | i <;> rcases y with _ | j <;> simp [completeBipartiteGraph] at hxy
            · simp only [B, Matrix.of_apply, neg_lt_zero, w]; positivity
            · simp only [B, Matrix.of_apply, neg_lt_zero, w]; positivity,
          fun x y hne hnot ↦ by
            rcases x with a | i <;> rcases y with b | j
            · exact absurd (congrArg Sum.inl (Subsingleton.elim a b)) hne
            · exact absurd (Or.inl ⟨rfl, rfl⟩) hnot
            · exact absurd (Or.inr ⟨rfl, rfl⟩) hnot
            · simp [B, show i ≠ j from fun h ↦ hne (congrArg Sum.inr h)],
          fun x ↦ by
            rcases x with _ | i <;> rw [Fintype.sum_sum_type, Fin.sum_univ_one] <;>
              simp [B, Finset.sum_neg_distrib]⟩
      refine ⟨B, hB, ?_⟩
      have hBw : bipWeight B = w := by ext i; simp [bipWeight, B]
      rw [bipStar_orderedMultList (by omega : 1 ≤ n - 1) hB]
      simp only [hBw]
      let U : List ℝ := (List.finRange ms.length).map fun j ↦ ((j.val + 1 : ℕ) : ℝ)
      have hU_pw : U.Pairwise (· < ·) := List.pairwise_iff_getElem.mpr fun _ _ _ _ hij ↦ by
        simp only [U, List.getElem_map, List.getElem_finRange]
        exact_mod_cast Nat.succ_lt_succ hij
      have hU_mem : ∀ x, x ∈ U ↔ x ∈ Finset.univ.image w := fun x ↦ by
        simp only [U, List.mem_map, List.mem_finRange, true_and, Finset.mem_image, Finset.mem_univ]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨eI ⟨j, ⟨0, hcomp_pos ms[j.val] (List.getElem_mem j.isLt)⟩⟩,
          by simpa only [w, Equiv.symm_apply_apply] using hj⟩, fun ⟨i, hi⟩ ↦ ⟨(eI.symm i).1, hi⟩⟩
      have hcnt_w : ∀ j : Fin ms.length,
          (Finset.univ.filter fun i : Fin (n - 1) ↦ w i = ((j.val + 1 : ℕ) : ℝ)).card =
            ms[j.val] := fun j ↦ by
        symm
        rw [← Fintype.card_fin ms[j.val], ← Finset.card_univ]
        refine Finset.card_bij (fun k _ ↦ eI ⟨j, k⟩) (fun k _ ↦ by simp [w])
          (fun _ _ _ _ h ↦ by simpa using eI.injective h) fun i hi ↦ ?_
        have hj : (eI.symm i).1 = j := Fin.ext (by
          have := Nat.cast_injective (Finset.mem_filter.mp hi).2; omega)
        have hlen : ms[(eI.symm i).1.val] = ms[j.val] :=
          congrArg (fun r : Fin ms.length ↦ ms[r.val]) hj
        refine ⟨Fin.cast hlen (eI.symm i).2, Finset.mem_univ _, ?_⟩
        rw [show (⟨j, Fin.cast hlen (eI.symm i).2⟩ :
            Σ r : Fin ms.length, Fin ms[r.val]) = eI.symm i from
          Sigma.ext hj.symm ((Fin.heq_ext_iff hlen.symm).mpr rfl), eI.apply_symm_apply]
      rw [sort_toFinset_eq_of_pairwise_lt hU_pw hU_mem]
      congr 1
      rw [List.flatMap_map, List.flatMap_congr (g := fun j : Fin ms.length ↦
          if 2 ≤ ms[j.val] then [ms[j.val] - 1, 1] else [1]) fun j _ ↦ by simp only [hcnt_w j],
        ← List.flatMap_map (f := fun j : Fin ms.length ↦ ms[j.val])
          (g := fun c ↦ if 2 ≤ c then [c - 1, 1] else [1]), List.map_getElem_finRange]
      exact hcomp_flat

/-- All possible ordered multiplicity lists among matrices in $\mathcal{S}_L(K_{1, n-1})$
expressed on `SimpleGraph.starGraph (⟨0, _⟩ : Fin n)` for `2 ≤ n` (`thm:staroml`). -/
theorem isOrderedMultListRealizable_starGraph_iff {n : ℕ} (hn : 2 ≤ n) {l : List ℕ} :
    IsOrderedMultListRealizable (SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n)) l ↔
      l.head? = some 1 ∧ l.getLast? = some 1 ∧ (∀ m ∈ l, 0 < m) ∧ l.sum = n ∧
        (∀ k : ℕ, (hk : k + 1 < l.length) → 2 ≤ l[k] → l[k + 1] = 1) := by
  rw [isOrderedMultListRealizable_iso (starGraphIsoCompleteBipartite n (by omega))]
  exact isOrderedMultListRealizable_star_iff hn

end StarOML

/-! ### Path maximum multiplicity and OML theorem -/

section PathOML

/-- The maximum eigenvalue multiplicity of the path graph $P_n$ (`1 ≤ n`) is `1`. -/
theorem maxMult_pathGraph (n : ℕ) (hn : 1 ≤ n) : maxMult (SimpleGraph.pathGraph n) = 1 := by
  classical
  apply le_antisymm
  · refine maxMult_le_of_forall fun A hA μ ↦ ?_
    rw [count_charpoly_roots_eq_finrank_ker
      (isHermitian_iff_isSymm.mpr (memSymmGraph_iff.mp hA).1) μ]
    let eval0 : LinearMap.ker (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).toLin' →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x.1 ⟨0, hn⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective eval0 := (injective_iff_map_eq_zero eval0).mpr fun x hx0 ↦ by
      have hmul : (A - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x.1 = 0 := x.2
      have hzero : ∀ k : ℕ, (hk : k < n) → x.1 ⟨k, hk⟩ = 0 := fun k ↦ by
        induction k using Nat.strongRecOn with | ind k ih =>
        intro hk
        cases k with
        | zero => exact hx0
        | succ m =>
          have hm : m < n := by omega
          have hrow := congrFun hmul ⟨m, hm⟩
          simp only [mulVec, dotProduct, Pi.zero_apply] at hrow
          rw [Finset.sum_eq_single ⟨m + 1, hk⟩ (fun j _ hne ↦ by
            by_cases hlt : j.val < m + 1
            · rw [ih j.val hlt j.isLt, mul_zero]
            · have hne_m : (⟨m, hm⟩ : Fin n) ≠ j := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hnot : ¬(SimpleGraph.pathGraph n).Adj ⟨m, hm⟩ j := by
                rw [SimpleGraph.pathGraph_adj]
                have : j.val ≠ m + 1 := fun h ↦ hne (Fin.ext h); dsimp; omega
              simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne_m,
                (memSymmGraph_iff.mp hA).2.2 _ _ hne_m hnot])
            (fun h ↦ absurd (Finset.mem_univ _) h)] at hrow
          have hne : (⟨m, hm⟩ : Fin n) ≠ ⟨m + 1, hk⟩ := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
            smul_zero, sub_zero] at hrow
          exact (mul_eq_zero.mp hrow).resolve_left ((memSymmGraph_iff.mp hA).2.1 ⟨m, hm⟩
            ⟨m + 1, hk⟩ (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)))
      exact Subtype.ext (funext fun v ↦ hzero v.val v.isLt)
    exact (LinearMap.finrank_le_finrank_of_injective hinj).trans (by simp)
  · have hL := lapMatrix_memGenLaplacian (SimpleGraph.pathGraph n)
    rw [← hL.count_zero_eq_one_of_connected (SimpleGraph.connected_pathGraph.mpr (by omega))]
    exact count_le_maxMult hL.memSymmGraph 0

/-- The only ordered multiplicity list realizable for the path graph $P_n$ (`1 ≤ n`) is
`(1, ..., 1)`. -/
theorem isOrderedMultListRealizable_pathGraph_iff {n : ℕ} (hn : 1 ≤ n) {l : List ℕ} :
    IsOrderedMultListRealizable (SimpleGraph.pathGraph n) l ↔ l = List.replicate n 1 := by
  rw [isOrderedMultListRealizable_iff]
  refine ⟨fun ⟨A, hA, hl⟩ ↦ hl ▸ ?_, fun hl ↦ hl ▸ ?_⟩
  · have hnodup : A.charpoly.roots.Nodup := Multiset.nodup_iff_count_le_one.mpr fun r ↦
      (count_le_maxMult hA.memSymmGraph r).trans (maxMult_pathGraph n hn).le
    simpa [Fintype.card_fin] using (orderedMultList_eq_replicate_one_iff hA.isHermitian).mpr hnodup
  · simpa [Fintype.card_fin] using isOrderedMultListRealizable_iff.mp
      (isOrderedMultListRealizable_replicate_one (SimpleGraph.connected_pathGraph.mpr (by omega)))

end PathOML

/-! ### 4-vertex graphs: `maxMult` bounds and OML theorems for `Paw`, `C_4`, and `K_4 - e` -/

section FourVertexOML

/-- No non-complete graph `G ≠ ⊤` on 4 vertices has a generalized Laplacian with ordered
multiplicity list `[1, 3]`. -/
theorem not_memGenLaplacian_mult_three_of_ne_top {G : SimpleGraph (Fin 4)} (hne : G ≠ ⊤)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : MemGenLaplacian G A) : orderedMultList A ≠ [1, 3] := by
  intro hEq
  by_cases hconn : G.Connected
  · have hle := maxMult_le_sub_two_of_connected_ne_top hconn (by simp) hne
    have h3mem : (3 : ℕ) ∈ orderedMultList A := by rw [hEq]; simp
    rw [orderedMultList_def] at h3mem
    obtain ⟨r, _, hr⟩ := List.mem_map.mp h3mem
    have := count_le_maxMult hA.memSymmGraph r
    simp only [Fintype.card_fin] at hle
    omega
  · have hcomp_ge : 2 ≤ Nat.card G.ConnectedComponent := by_contra fun hlt ↦ by
      have hpos : 0 < Nat.card G.ConnectedComponent :=
        Nat.card_pos_iff.mpr ⟨⟨G.connectedComponentMk 0⟩, Finite.of_fintype _⟩
      obtain ⟨c, hc⟩ := Nat.card_eq_one_iff_exists.mp (by omega : Nat.card G.ConnectedComponent = 1)
      exact hconn (SimpleGraph.Connected.mk fun _ _ ↦
        SimpleGraph.ConnectedComponent.exact ((hc _).trans (hc _).symm))
    have hcnt0 : 2 ≤ A.charpoly.roots.count 0 := hA.count_zero_charpoly_roots ▸ hcomp_ge
    set s := A.charpoly.roots.toFinset
    have h0fin : (0 : ℝ) ∈ s := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
    obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil (show s.sort (· ≤ ·) ≠ [] from fun h ↦ by
      have := (Finset.mem_sort (r := (· ≤ ·))).mpr h0fin; simp [h] at this)
    have hx0 : x = 0 := le_antisymm (by
        have hpw := s.pairwise_sort (· ≤ ·)
        rw [hxs, List.pairwise_cons] at hpw
        exact (List.mem_cons.mp (hxs ▸ (Finset.mem_sort (r := (· ≤ ·))).mpr h0fin)).elim
          (fun h ↦ h.symm.le) (hpw.1 0))
      (hA.nonneg_of_mem_charpoly_roots
        (Multiset.mem_toFinset.mp ((Finset.mem_sort (r := (· ≤ ·))).mp (by rw [hxs]; simp))))
    have hhead : (orderedMultList A).head? = some (A.charpoly.roots.count 0) := by
      rw [orderedMultList_def]
      change ((s.sort (· ≤ ·)).map fun r ↦ A.charpoly.roots.count r).head? = _
      rw [hxs, hx0]
      simp
    rw [hEq] at hhead
    simp only [List.head?_cons, Option.some.injEq] at hhead
    omega

private theorem orderedMultList_mem_four_of_maxMult_le_two {G : SimpleGraph (Fin 4)}
    (hG : G.Connected) (hM : maxMult G ≤ 2) {A : Matrix (Fin 4) (Fin 4) ℝ}
    (hA : MemGenLaplacian G A) :
    orderedMultList A ∈ ({[1, 1, 1, 1], [1, 1, 2], [1, 2, 1]} : Set (List ℕ)) := by
  have hhead := hA.orderedMultList_head? hG
  have hpos : ∀ m ∈ orderedMultList A, 0 < m := fun _ hm ↦ orderedMultList_pos_of_mem hm
  have hle : ∀ m ∈ orderedMultList A, m ≤ 2 := fun m hm ↦ by
    rw [orderedMultList_def] at hm
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hm
    exact (count_le_maxMult hA.memSymmGraph r).trans hM
  have hsum : (orderedMultList A).sum = 4 := by
    rw [orderedMultList_sum_eq_card hA.isHermitian, Fintype.card_fin]
  rcases hl : orderedMultList A with _ | ⟨a, rest⟩
  · simp [hl] at hhead
  · simp only [hl, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    rcases rest with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _⟩⟩⟩⟩
    · simp [hl] at hsum
    · have := hle b (by simp [hl]); simp [hl] at hsum; omega
    · have := hpos b (by simp [hl]); have := hle b (by simp [hl])
      have := hpos c (by simp [hl]); have := hle c (by simp [hl])
      simp only [hl, List.sum_cons, List.sum_nil, add_zero] at hsum
      rcases (show (b = 1 ∧ c = 2) ∨ (b = 2 ∧ c = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
    · have := hpos b (by simp [hl]); have := hpos c (by simp [hl]); have := hpos d (by simp [hl])
      simp only [hl, List.sum_cons, List.sum_nil, add_zero] at hsum
      obtain ⟨rfl, rfl, rfl⟩ : b = 1 ∧ c = 1 ∧ d = 1 := by omega
      simp
    · have := hpos b (by simp [hl]); have := hpos c (by simp [hl])
      have := hpos d (by simp [hl]); have := hpos e (by simp [hl])
      simp only [hl, List.sum_cons] at hsum
      omega

private theorem orderedMultList_fin4_three {A : Matrix (Fin 4) (Fin 4) ℝ} {a b c : ℝ}
    (ha : 0 < a) (hab : a < b) (hroots : A.charpoly.roots = {0, a, c, b}) (hc : c = a ∨ c = b) :
    orderedMultList A = if c = a then [1, 2, 1] else [1, 1, 2] := by
  have hL : ([0, a, b] : List ℝ).Pairwise (· < ·) := by simp [ha, hab, ha.trans hab]
  have hmem : ∀ x, x ∈ ([0, a, b] : List ℝ) ↔ x ∈ A.charpoly.roots.toFinset := fun x ↦ by
    rcases hc with rfl | rfl <;> (rw [hroots]; simp [or_comm])
  rw [orderedMultList_def, sort_toFinset_eq_of_pairwise_lt hL hmem, hroots]
  have h0a := ha.ne
  have h0b := (ha.trans hab).ne
  have hab' := hab.ne
  rcases hc with rfl | rfl <;>
    simp [Multiset.count_cons, h0a, h0a.symm, h0b, h0b.symm, hab', hab'.symm]

private theorem fin4_int_roots (A : Fin 4 → Fin 4 → ℤ) (v : Fin 4 → Fin 4 → ℤ)
    (μ : Fin 4 → ℤ) (hne : ∀ i, ∃ j, v i j ≠ 0)
    (horth : ∀ i j, i ≠ j → ∑ k, v i k * v j k = 0)
    (heig : ∀ i j, ∑ k, A j k * v i k = μ i * v i j) :
    (Matrix.of fun i j ↦ (A i j : ℝ)).charpoly.roots =
      {(μ 0 : ℝ), (μ 1 : ℝ), (μ 2 : ℝ), (μ 3 : ℝ)} := by
  have h := charpoly_roots_of_orthogonal_eigenvectors (V := Fin 4) (ι := Fin 4) rfl
    (A := Matrix.of fun i j ↦ (A i j : ℝ)) (fun i j ↦ (v i j : ℝ)) (fun i ↦ (μ i : ℝ))
    (fun i h0 ↦ by obtain ⟨j, hj⟩ := hne i; exact hj (Int.cast_eq_zero.mp (congrFun h0 j)))
    (fun i j hij ↦ by simp only [dotProduct]; exact_mod_cast horth i j hij)
    (fun i ↦ by
      ext j
      simp only [mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast heig i j)
  rw [h, show (Finset.univ : Finset (Fin 4)).val = {0, 1, 2, 3} by decide]
  simp

private theorem fin4_int_genLaplacian (G : SimpleGraph (Fin 4))
    (A : Fin 4 → Fin 4 → ℤ) (hsym : ∀ i j, A i j = A j i)
    (hneg : ∀ i j, G.Adj i j → A i j < 0)
    (hzero : ∀ i j, i ≠ j → ¬G.Adj i j → A i j = 0) (hrow : ∀ i, ∑ j, A i j = 0) :
    MemGenLaplacian G (Matrix.of fun i j ↦ (A i j : ℝ)) :=
  memGenLaplacian_iff.mpr
    ⟨by ext i j; simp only [transpose_apply, Matrix.of_apply]; exact_mod_cast hsym j i,
     fun i j h ↦ by simpa using (Int.cast_lt (R := ℝ)).mpr (hneg i j h),
     fun i j hne h ↦ by simpa using congrArg (Int.cast : ℤ → ℝ) (hzero i j hne h),
     fun i ↦ by simpa using congrArg (Int.cast : ℤ → ℝ) (hrow i)⟩

private theorem lapMatrix_of_intCast (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] :
    (Matrix.of fun i j ↦ ((G.lapMatrix ℤ) i j : ℝ)) = G.lapMatrix ℝ := by
  ext i j
  simp only [Matrix.of_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem pawGraph_connected : SimpleGraph.pawGraph.Connected :=
  SimpleGraph.isTree_pawSpanningTree.connected.mono SimpleGraph.pawSpanningTree_le_pawGraph

private theorem diamondGraph_connected : SimpleGraph.diamondGraph.Connected := by
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  have h1 : ∀ x : Fin 4, SimpleGraph.diamondGraph.Reachable x 1 := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Adj.reachable (SimpleGraph.diamondGraph_adj.mpr (by decide))
    · exact SimpleGraph.Reachable.refl 1
    · exact SimpleGraph.Adj.reachable (SimpleGraph.diamondGraph_adj.mpr (by decide))
    · exact SimpleGraph.Adj.reachable (SimpleGraph.diamondGraph_adj.mpr (by decide))
  exact (h1 u).trans (h1 v).symm

private theorem paw_witness_1_1_2 :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, MemGenLaplacian SimpleGraph.pawGraph A ∧
      A.charpoly.roots = {0, 2, 8, 8} := by
  let A : Fin 4 → Fin 4 → ℤ :=
    ![![5, -3, -2, 0], ![-3, 5, -2, 0], ![-2, -2, 6, -2], ![0, 0, -2, 2]]
  refine ⟨Matrix.of fun i j ↦ (A i j : ℝ), fin4_int_genLaplacian SimpleGraph.pawGraph A (by decide)
    (by simp only [SimpleGraph.pawGraph_adj]; decide)
    (by simp only [SimpleGraph.pawGraph_adj]; decide) (by decide), ?_⟩
  simpa using fin4_int_roots A
    ![![1, 1, 1, 1], ![1, 1, 0, -2], ![1, -1, 0, 0], ![1, 1, -3, 1]] ![0, 2, 8, 8]
    (by decide) (by decide) (by decide)

private theorem paw_witness_1_2_1 :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, MemGenLaplacian SimpleGraph.pawGraph A ∧
      A.charpoly.roots = {0, 5, 5, 24} := by
  let A : Fin 4 → Fin 4 → ℤ :=
    ![![4, -1, -3, 0], ![-1, 4, -3, 0], ![-3, -3, 16, -10], ![0, 0, -10, 10]]
  refine ⟨Matrix.of fun i j ↦ (A i j : ℝ), fin4_int_genLaplacian SimpleGraph.pawGraph A (by decide)
    (by simp only [SimpleGraph.pawGraph_adj]; decide)
    (by simp only [SimpleGraph.pawGraph_adj]; decide) (by decide), ?_⟩
  simpa using fin4_int_roots A
    ![![1, 1, 1, 1], ![1, -1, 0, 0], ![3, 3, -2, -4], ![1, 1, -7, 5]] ![0, 5, 5, 24]
    (by decide) (by decide) (by decide)

private theorem cycleGraph_four_lapMatrix_roots :
    ((SimpleGraph.cycleGraph 4).lapMatrix ℝ).charpoly.roots = {0, 2, 2, 4} := by
  rw [← lapMatrix_of_intCast]
  simpa using fin4_int_roots ((SimpleGraph.cycleGraph 4).lapMatrix ℤ)
    ![![1, 1, 1, 1], ![1, 0, -1, 0], ![0, 1, 0, -1], ![1, -1, 1, -1]] ![0, 2, 2, 4]
    (by decide) (by decide) (by decide)

private theorem k4MinusEdge_witness_1_2_1 :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ, MemGenLaplacian SimpleGraph.diamondGraph A ∧
      A.charpoly.roots = {0, 4, 4, 10} := by
  let A : Fin 4 → Fin 4 → ℤ :=
    ![![4, -1, -3, 0], ![-1, 3, -1, -1], ![-3, -1, 7, -3], ![0, -1, -3, 4]]
  refine ⟨Matrix.of fun i j ↦ (A i j : ℝ),
    fin4_int_genLaplacian SimpleGraph.diamondGraph A (by decide)
    (by simp only [SimpleGraph.diamondGraph_adj]; decide)
    (by simp only [SimpleGraph.diamondGraph_adj]; decide) (by decide), ?_⟩
  simpa using fin4_int_roots A
    ![![1, 1, 1, 1], ![1, 0, 0, -1], ![1, -3, 1, 1], ![1, 0, -2, 1]] ![0, 4, 4, 10]
    (by decide) (by decide) (by decide)

private theorem k4MinusEdge_lapMatrix_roots :
    (SimpleGraph.diamondGraph.lapMatrix ℝ).charpoly.roots = {0, 2, 4, 4} := by
  rw [← lapMatrix_of_intCast]
  simpa using fin4_int_roots (SimpleGraph.diamondGraph.lapMatrix ℤ)
    ![![1, 1, 1, 1], ![1, 0, 0, -1], ![0, -1, 1, 0], ![1, -1, -1, 1]] ![0, 2, 4, 4]
    (by decide) (by decide) (by decide)

private theorem maxMult_fin4_eq_two {G : SimpleGraph (Fin 4)} (hG : G.Connected)
    (hne : G ≠ ⊤) {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : MemGenLaplacian G A) (r : ℝ)
    (hr : A.charpoly.roots.count r = 2) : maxMult G = 2 :=
  le_antisymm (by simpa using maxMult_le_sub_two_of_connected_ne_top hG (by simp) hne)
    (hr ▸ count_le_maxMult hA.memSymmGraph r)

/-- The maximum eigenvalue multiplicity of the paw graph (`SimpleGraph.pawGraph`) is `2`. -/
theorem maxMult_pawGraph : maxMult SimpleGraph.pawGraph = 2 := by
  obtain ⟨A, hA, hroots⟩ := paw_witness_1_1_2
  exact maxMult_fin4_eq_two pawGraph_connected
    (fun h ↦ by
      have : SimpleGraph.pawGraph.Adj 0 3 := h ▸ (by decide)
      simp [SimpleGraph.pawGraph_adj] at this)
    hA 8 (by rw [hroots]; norm_num)

/-- The maximum eigenvalue multiplicity of the 4-cycle $C_4$ is `2`. -/
theorem maxMult_cycleGraph_four : maxMult (SimpleGraph.cycleGraph 4) = 2 :=
  maxMult_fin4_eq_two (SimpleGraph.Connected.mk SimpleGraph.preconnected_cycleGraph)
    (fun h ↦ absurd (show (SimpleGraph.cycleGraph 4).Adj 0 2 from h ▸ (by decide)) (by decide))
    (lapMatrix_memGenLaplacian (SimpleGraph.cycleGraph 4)) 2
    (by rw [cycleGraph_four_lapMatrix_roots]; norm_num)

/-- The maximum eigenvalue multiplicity of $K_4 - e$ (`SimpleGraph.diamondGraph`) is `2`. -/
theorem maxMult_k4MinusEdge : maxMult SimpleGraph.diamondGraph = 2 :=
  maxMult_fin4_eq_two diamondGraph_connected SimpleGraph.diamondGraph_ne_top
    (lapMatrix_memGenLaplacian SimpleGraph.diamondGraph) 4
    (by rw [k4MinusEdge_lapMatrix_roots]; norm_num)

/-- All possible ordered multiplicity lists among matrices in $\mathcal{S}_L(\mathrm{Paw})$
(`SimpleGraph.pawGraph`) are `[1, 1, 1, 1]`, `[1, 1, 2]`, and `[1, 2, 1]`. -/
theorem isOrderedMultListRealizable_pawGraph_iff {l : List ℕ} :
    IsOrderedMultListRealizable SimpleGraph.pawGraph l ↔
      l ∈ ({[1, 1, 1, 1], [1, 1, 2], [1, 2, 1]} : Set (List ℕ)) := by
  rw [isOrderedMultListRealizable_iff]
  refine ⟨fun ⟨_, hA, hl⟩ ↦ hl ▸
    orderedMultList_mem_four_of_maxMult_le_two pawGraph_connected maxMult_pawGraph.le hA,
    fun hl ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl
  · simpa [Fintype.card_fin] using isOrderedMultListRealizable_iff.mp
      (isOrderedMultListRealizable_replicate_one pawGraph_connected)
  · obtain ⟨A, hA, hroots⟩ := paw_witness_1_1_2
    refine ⟨A, hA, ?_⟩
    simpa using orderedMultList_fin4_three (a := 2) (b := 8) (c := 8)
      (by norm_num) (by norm_num) hroots (Or.inr rfl)
  · obtain ⟨A, hA, hroots⟩ := paw_witness_1_2_1
    refine ⟨A, hA, ?_⟩
    simpa using orderedMultList_fin4_three (a := 5) (b := 24) (c := 5)
      (by norm_num) (by norm_num) hroots (Or.inl rfl)

/-- All possible ordered multiplicity lists among matrices in $\mathcal{S}_L(C_4)$ are
`[1, 1, 1, 1]` and `[1, 2, 1]`. -/
theorem isOrderedMultListRealizable_cycleGraph_four_iff {l : List ℕ} :
    IsOrderedMultListRealizable (SimpleGraph.cycleGraph 4) l ↔
      l ∈ ({[1, 1, 1, 1], [1, 2, 1]} : Set (List ℕ)) := by
  have hconn : (SimpleGraph.cycleGraph 4).Connected :=
    SimpleGraph.Connected.mk SimpleGraph.preconnected_cycleGraph
  rw [isOrderedMultListRealizable_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hmem := orderedMultList_mem_four_of_maxMult_le_two hconn maxMult_cycleGraph_four.le hA
    have hlast := hA.orderedMultList_getLast?_of_bipartite hconn
      (SimpleGraph.IsBipartite.cycleGraph_of_even (by decide))
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem ⊢
    rcases hmem with h | h | h
    · exact Or.inl h
    · rw [h] at hlast; simp at hlast
    · exact Or.inr h
  · intro hl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl
    · simpa [Fintype.card_fin] using isOrderedMultListRealizable_iff.mp
        (isOrderedMultListRealizable_replicate_one hconn)
    · refine ⟨(SimpleGraph.cycleGraph 4).lapMatrix ℝ,
        lapMatrix_memGenLaplacian (SimpleGraph.cycleGraph 4), ?_⟩
      simpa using orderedMultList_fin4_three (a := 2) (b := 4) (c := 2)
        (by norm_num) (by norm_num) cycleGraph_four_lapMatrix_roots (Or.inl rfl)

/-- All possible ordered multiplicity lists among matrices in $\mathcal{S}_L(K_4 - e)$
(`SimpleGraph.diamondGraph`) are `[1, 1, 1, 1]`, `[1, 1, 2]`, and `[1, 2, 1]`. -/
theorem isOrderedMultListRealizable_k4MinusEdge_iff {l : List ℕ} :
    IsOrderedMultListRealizable SimpleGraph.diamondGraph l ↔
      l ∈ ({[1, 1, 1, 1], [1, 1, 2], [1, 2, 1]} : Set (List ℕ)) := by
  rw [isOrderedMultListRealizable_iff]
  refine ⟨fun ⟨_, hA, hl⟩ ↦ hl ▸
    orderedMultList_mem_four_of_maxMult_le_two diamondGraph_connected maxMult_k4MinusEdge.le hA,
    fun hl ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl
  rcases hl with rfl | rfl | rfl
  · simpa [Fintype.card_fin] using isOrderedMultListRealizable_iff.mp
      (isOrderedMultListRealizable_replicate_one diamondGraph_connected)
  · refine ⟨SimpleGraph.diamondGraph.lapMatrix ℝ,
      lapMatrix_memGenLaplacian SimpleGraph.diamondGraph, ?_⟩
    simpa using orderedMultList_fin4_three (a := 2) (b := 4) (c := 4)
      (by norm_num) (by norm_num) k4MinusEdge_lapMatrix_roots (Or.inr rfl)
  · obtain ⟨A, hA, hroots⟩ := k4MinusEdge_witness_1_2_1
    refine ⟨A, hA, ?_⟩
    simpa using orderedMultList_fin4_three (a := 4) (b := 10) (c := 4)
      (by norm_num) (by norm_num) hroots (Or.inl rfl)

end FourVertexOML

end Papers.arxiv_2411_00292
