module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk on Johnson graph", arXiv:2411.01468 (v1), https://arxiv.org/abs/2411.01468.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Papers.arxiv_2411_01468.Model

import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Distance-Shell Reduction, Detailed Balance, and Symmetrized Walk Matrix

Formalizes the distance-shell partition of $V(J(n, k))$, the intersection numbers
$a_j, b_j, c_j$, the projected random walk transition matrix $T$, the stationary weights $\pi$,
detailed balance, the symmetrized matrix $J = D_\pi^{1/2} T D_\pi^{-1/2}$, and isospectrality
between $T$ and $J$ from Section 4 (`\label{sec_proof}`, lines 392–502) of Taisuke Hosaka and
Etsuo Segawa, *Pulsation of quantum walk on Johnson graph* (`arXiv:2411.01468v1`).

## Main declarations

- `Papers.arxiv_2411_01468.shellJ`, `Papers.arxiv_2411_01468.mem_shellJ_iff`,
  `Papers.arxiv_2411_01468.mem_shellJ_iff_dist`, `Papers.arxiv_2411_01468.shellJ_zero`,
  `Papers.arxiv_2411_01468.shellJ_pairwiseDisjoint`,
  `Papers.arxiv_2411_01468.biUnion_shellJ_eq_univ`, `Papers.arxiv_2411_01468.card_shellJ`,
  `Papers.arxiv_2411_01468.sum_card_shellJ`
- `Papers.arxiv_2411_01468.johnsonA`, `Papers.arxiv_2411_01468.johnsonB`,
  `Papers.arxiv_2411_01468.johnsonC`,
  `Papers.arxiv_2411_01468.johnsonA_add_johnsonB_add_johnsonC`,
  `Papers.arxiv_2411_01468.johnsonB_mul_card_shell_eq_johnsonC_mul_card_shell`,
  `Papers.arxiv_2411_01468.card_neighbors_in_prev_shell`,
  `Papers.arxiv_2411_01468.card_neighbors_in_same_shell`,
  `Papers.arxiv_2411_01468.card_neighbors_in_next_shell`
- `Papers.arxiv_2411_01468.projWalkMatrix`, `Papers.arxiv_2411_01468.unnormPiWeight`,
  `Papers.arxiv_2411_01468.normPiWeight`, `Papers.arxiv_2411_01468.piStarLeafWeight`,
  `Papers.arxiv_2411_01468.piStarLeafWeight_add_sum_normPiWeight`,
  `Papers.arxiv_2411_01468.detailedBalance_projWalkMatrix`,
  `Papers.arxiv_2411_01468.symWalkMatrix`, `Papers.arxiv_2411_01468.symWalkMatrix_eq_normPi`,
  `Papers.arxiv_2411_01468.isSymm_symWalkMatrix`,
  `Papers.arxiv_2411_01468.isHermitian_symWalkMatrix`
- `Papers.arxiv_2411_01468.charpoly_projWalkMatrix_eq_symWalkMatrix`,
  `Papers.arxiv_2411_01468.projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec`,
  `Papers.arxiv_2411_01468.projWalkMatrix_map_mulVec_iff_symWalkMatrix_map_mulVec`

## Source correspondence

Corresponds to `main.tex`, Section 4 (`\label{sec_proof}`,
lines 392–502):
- Distance shells $X_j = \{v \in V(J(n, k)) \mid |v \cap v^*| = k - j\}$ and cardinalities
  $|X_j| = \binom{k}{j}\binom{n-k}{j}$: `shellJ`, `mem_shellJ_iff`, `mem_shellJ_iff_dist`,
  `shellJ_zero`, `shellJ_pairwiseDisjoint`, `biUnion_shellJ_eq_univ`, `card_shellJ`,
  `sum_card_shellJ`.
- Intersection numbers $a_j = j(n - 2j)$, $b_j = (k - j)(n - k - j)$, $c_j = j^2$, identity
  `\eqref{eq: dist}`, and shell-to-shell neighbor counts: `johnsonA`, `johnsonB`, `johnsonC`,
  `johnsonA_add_johnsonB_add_johnsonC`, `johnsonB_mul_card_shell_eq_johnsonC_mul_card_shell`,
  `card_neighbors_in_prev_shell`, `card_neighbors_in_same_shell`, `card_neighbors_in_next_shell`.
- Projected transition matrix $T$, stationary weights $\pi$, detailed balance `\eqref{eq: DBC}`,
  and symmetrized matrix $J = D_\pi^{1/2} T D_\pi^{-1/2}$: `projWalkMatrix`, `unnormPiWeight`,
  `normPiWeight`, `piStarLeafWeight`, `piStarLeafWeight_add_sum_normPiWeight`,
  `detailedBalance_projWalkMatrix`, `symWalkMatrix`, `symWalkMatrix_eq_normPi`,
  `isSymm_symWalkMatrix`, `isHermitian_symWalkMatrix`.
- Isospectrality $\mathrm{Spec}(T) = \mathrm{Spec}(J)$ and eigenvector correspondence:
  `charpoly_projWalkMatrix_eq_symWalkMatrix`,
  `projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec`,
  `projWalkMatrix_map_mulVec_iff_symWalkMatrix_map_mulVec`.

## Formalization Notes

None in the formalized statements; in `main.tex` (line 463), `\eqref{eq: DBC}` prints
$q_j \pi_j = p_j \pi_{j+1}$ with index $p_j$ instead of $p_{j+1}$ (and $x \pi_0 = p_1 \pi_1$ at
$j = 0$), and line 459 omits the factor of $2$ in the denominator $2m + |A_J|$ of $C_\pi$.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2411_01468

/-! ### 1. Distance Shells $X_j$ and Exact Cardinalities -/

/-- The $j$-th distance shell $X_j = \{v \in V(J(n, k)) \mid |v \cap v^*| = k - j\}$ around the
distinguished vertex $v^*$ in the Johnson graph $J(n, k)$. -/
def shellJ (n k : ℕ) (vStar : JohnsonVertex n k) (j : ℕ) : Finset (JohnsonVertex n k) :=
  Finset.univ.filter fun v ↦ (v.1 ∩ vStar.1).card = k - j

/-- Definitional expansion of `shellJ`. -/
theorem shellJ_def (n k : ℕ) (vStar : JohnsonVertex n k) (j : ℕ) :
    shellJ n k vStar j = Finset.univ.filter fun v ↦ (v.1 ∩ vStar.1).card = k - j := rfl

/-- Membership characterization for `shellJ`. -/
@[simp, grind =]
theorem mem_shellJ_iff {n k j : ℕ} {vStar v : JohnsonVertex n k} :
    v ∈ shellJ n k vStar j ↔ (v.1 ∩ vStar.1).card = k - j := by
  simp [shellJ]

/-- For $j \le k$, membership in $X_j$ is equivalent to shortest-path distance $j$ from $v^*$ in
$J(n, k)$. -/
theorem mem_shellJ_iff_dist {n k j : ℕ} (hj : j ≤ k) {vStar v : JohnsonVertex n k} :
    v ∈ shellJ n k vStar j ↔ (SimpleGraph.johnsonGraph (Fin n) k).dist vStar v = j := by
  rw [mem_shellJ_iff, SimpleGraph.dist_johnsonGraph, Finset.inter_comm vStar.1 v.1]
  have hle : (v.1 ∩ vStar.1).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
  omega

/-- The $0$-th distance shell around $v^*$ is the singleton $\{v^*\}$. -/
theorem shellJ_zero (n k : ℕ) (vStar : JohnsonVertex n k) : shellJ n k vStar 0 = {vStar} := by
  rcases vStar with ⟨sStar, hsStar⟩
  ext ⟨s, hs⟩
  rw [mem_shellJ_iff, Finset.mem_singleton, Subtype.mk.injEq, Nat.sub_zero]
  dsimp only
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rw [Finset.inter_self, hsStar]⟩
  have h1 : s ∩ sStar = s :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have h2 : s ∩ sStar = sStar :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact h1.symm.trans h2

/-- Distinct distance shells $X_{j_1}$ and $X_{j_2}$ with $j_1, j_2 \le k$ are disjoint. -/
theorem shellJ_pairwiseDisjoint {n k j₁ j₂ : ℕ} (vStar : JohnsonVertex n k)
    (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) (hne : j₁ ≠ j₂) :
    Disjoint (shellJ n k vStar j₁) (shellJ n k vStar j₂) := by
  refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne ?_
  rw [mem_shellJ_iff] at hv₁ hv₂
  omega

/-- The distance shells $X_0, \dots, X_k$ cover all vertices of $J(n, k)$. -/
theorem biUnion_shellJ_eq_univ (n k : ℕ) (vStar : JohnsonVertex n k) :
    (Finset.range (k + 1)).biUnion (shellJ n k vStar) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_shellJ_iff, Finset.mem_univ, iff_true]
  have hle : (v.1 ∩ vStar.1).card ≤ k := (Finset.card_le_card Finset.inter_subset_left).trans_eq v.2
  exact ⟨k - (v.1 ∩ vStar.1).card, by omega, by omega⟩

/-- The cardinality of the $j$-th distance shell is $|X_j| = \binom{k}{j}\binom{n - k}{j}$ for
$j \le k$. -/
theorem card_shellJ {n k j : ℕ} (vStar : JohnsonVertex n k) (hj : j ≤ k) :
    (shellJ n k vStar j).card = Nat.choose k j * Nat.choose (n - k) j := by
  let P := vStar.1.powersetCard (k - j) ×ˢ (Finset.univ \ vStar.1).powersetCard j
  have hcardP : P.card = Nat.choose k j * Nat.choose (n - k) j := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin, vStar.2, Nat.choose_symm hj]
  rw [← hcardP]
  refine Finset.card_bij (fun v _ ↦ (v.1 ∩ vStar.1, v.1 \ vStar.1))
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ ?_) (fun p hp ↦ ?_)
  · rw [mem_shellJ_iff] at hv
    have hsd := Finset.card_sdiff_add_card_inter v.1 vStar.1
    rw [v.2, hv] at hsd
    have hsd_card : (v.1 \ vStar.1).card = j := by omega
    refine Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hv⟩,
      Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _)
        (Finset.Subset.refl _), hsd_card⟩⟩
  · have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    dsimp only at h1 h2
    exact Subtype.ext ((Finset.sdiff_union_inter v₁.1 vStar.1).symm.trans
      (by rw [h1, h2, Finset.sdiff_union_inter]))
  · rcases p with ⟨A, B⟩
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    rcases hp with ⟨⟨hAv, hAc⟩, ⟨hBv, hBc⟩⟩
    have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
      (Finset.mem_sdiff.mp (hBv hxB)).2 (hAv hxA)
    let v : JohnsonVertex n k := ⟨A ∪ B, by
      rw [Finset.card_union_of_disjoint hdisj, hAc, hBc]; omega⟩
    have hinter : v.1 ∩ vStar.1 = A := by
      ext x; simp only [v, Finset.mem_inter, Finset.mem_union]
      exact ⟨by rintro ⟨hxA | hxB, hxv⟩; exacts [hxA, ((Finset.mem_sdiff.mp (hBv hxB)).2 hxv).elim],
        fun hxA ↦ ⟨Or.inl hxA, hAv hxA⟩⟩
    have hsdiff : v.1 \ vStar.1 = B := by
      ext x; simp only [v, Finset.mem_sdiff, Finset.mem_union]
      exact ⟨by rintro ⟨hxA | hxB, hnxv⟩; exacts [(hnxv (hAv hxA)).elim, hxB],
        fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBv hxB)).2⟩⟩
    refine ⟨v, mem_shellJ_iff.mpr (hinter ▸ hAc), Prod.ext hinter hsdiff⟩

/-- Vandermonde's identity for the shell cardinalities:
$\sum_{j=0}^{k} \binom{k}{j}\binom{n - k}{j} = \binom{n}{k}$ for $k \le n$. -/
theorem sum_card_shellJ {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1), Nat.choose k j * Nat.choose (n - k) j = Nat.choose n k := by
  have hadd : k + (n - k) = n := Nat.add_sub_of_le hk
  conv_rhs => rw [← hadd, Nat.add_choose_eq]
  symm
  refine Finset.sum_nbij (fun ij : ℕ × ℕ ↦ ij.2)
    (fun ij hij ↦ by
      simp only [Finset.mem_antidiagonal] at hij
      exact Finset.mem_range.mpr (by omega))
    (fun ij₁ hij₁ ij₂ hij₂ h ↦ by
      simp only [Finset.mem_coe, Finset.mem_antidiagonal] at hij₁ hij₂
      dsimp only at h
      exact Prod.ext (by omega) h)
    (fun j hj ↦ by
      simp only [Finset.mem_coe, Finset.mem_range] at hj
      exact ⟨(k - j, j), Finset.mem_coe.mpr (Finset.mem_antidiagonal.mpr (by omega)), rfl⟩)
    (fun ij hij ↦ by
      simp only [Finset.mem_antidiagonal] at hij
      have hfst : ij.1 = k - ij.2 := by omega
      rw [hfst, Nat.choose_symm (by omega : ij.2 ≤ k)])

/-! ### 2. Intersection Numbers of $J(n, k)$ and Neighbor Shell Counts -/

/-- The intersection number $a_j = j(n - 2j)$ counting neighbors of $v \in X_j$ inside $X_j$. -/
def johnsonA (n j : ℕ) : ℕ := j * (n - 2 * j)

/-- Definitional expansion of `johnsonA`. -/
theorem johnsonA_def (n j : ℕ) : johnsonA n j = j * (n - 2 * j) := rfl

/-- The intersection number $b_j = (k - j)(n - k - j)$ counting neighbors of $v \in X_j$ inside
$X_{j+1}$. -/
def johnsonB (n k j : ℕ) : ℕ := (k - j) * (n - k - j)

/-- Definitional expansion of `johnsonB`. -/
theorem johnsonB_def (n k j : ℕ) : johnsonB n k j = (k - j) * (n - k - j) := rfl

/-- The intersection number $c_j = j^2$ counting neighbors of $v \in X_j$ inside $X_{j-1}$. -/
def johnsonC (j : ℕ) : ℕ := j ^ 2

/-- Definitional expansion of `johnsonC`. -/
theorem johnsonC_def (j : ℕ) : johnsonC j = j ^ 2 := rfl

/-- Partition of the degree $d = k(n - k)$ into intersection numbers: $a_j + b_j + c_j = k(n - k)$
for $2k \le n$ and $j \le k$. -/
theorem johnsonA_add_johnsonB_add_johnsonC {n k j : ℕ} (h2k : 2 * k ≤ n) (hj : j ≤ k) :
    johnsonA n j + johnsonB n k j + johnsonC j = k * (n - k) := by
  dsimp only [johnsonA, johnsonB, johnsonC]
  zify [show 2 * j ≤ n by omega, hj, show j ≤ n - k by omega, show k ≤ n by omega]
  ring

/-- Detailed-balance identity for shell sizes: $b_j |X_j| = c_{j+1} |X_{j+1}|$. -/
theorem johnsonB_mul_card_shell_eq_johnsonC_mul_card_shell (n k j : ℕ) :
    johnsonB n k j * (Nat.choose k j * Nat.choose (n - k) j) =
      johnsonC (j + 1) * (Nat.choose k (j + 1) * Nat.choose (n - k) (j + 1)) := by
  have h1 := Nat.choose_succ_right_eq k j
  have h2 := Nat.choose_succ_right_eq (n - k) j
  dsimp only [johnsonB, johnsonC]
  calc (k - j) * (n - k - j) * (Nat.choose k j * Nat.choose (n - k) j)
      = (Nat.choose k j * (k - j)) * (Nat.choose (n - k) j * (n - k - j)) := by ring
    _ = (Nat.choose k (j + 1) * (j + 1)) * (Nat.choose (n - k) (j + 1) * (j + 1)) := by
          rw [← h1, ← h2]
    _ = (j + 1) ^ 2 * (Nat.choose k (j + 1) * Nat.choose (n - k) (j + 1)) := by ring

private def swapVertex {n k : ℕ} (v : JohnsonVertex n k) (a : Fin n) (ha : a ∈ v.1)
    (b : Fin n) (hb : b ∉ v.1) : JohnsonVertex n k :=
  ⟨insert b (v.1.erase a), by
    have hnot : b ∉ v.1.erase a := fun h ↦ hb (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one ha, v.2]⟩

private lemma adj_swapVertex {n k : ℕ} (v : JohnsonVertex n k) {a : Fin n} (ha : a ∈ v.1)
    {b : Fin n} (hb : b ∉ v.1) :
    (SimpleGraph.johnsonGraph (Fin n) k).Adj v (swapVertex v a ha b hb) := by
  rw [SimpleGraph.johnsonGraph_adj]
  have hinter : v.1 ∩ (swapVertex v a ha b hb).1 = v.1.erase a := by
    ext x
    simp only [swapVertex, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
    exact ⟨by rintro ⟨hxv, rfl | ⟨hne, _⟩⟩; exacts [(hb hxv).elim, ⟨hne, hxv⟩],
      fun ⟨hne, hxv⟩ ↦ ⟨hxv, Or.inr ⟨hne, hxv⟩⟩⟩
  rw [hinter, Finset.card_erase_add_one ha, v.2]

private lemma swapVertex_injective {n k : ℕ} (v : JohnsonVertex n k)
    {a₁ a₂ b₁ b₂ : Fin n} (ha₁ : a₁ ∈ v.1) (hb₁ : b₁ ∉ v.1) (ha₂ : a₂ ∈ v.1) (hb₂ : b₂ ∉ v.1)
    (h : swapVertex v a₁ ha₁ b₁ hb₁ = swapVertex v a₂ ha₂ b₂ hb₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hval : insert b₁ (v.1.erase a₁) = insert b₂ (v.1.erase a₂) := congrArg Subtype.val h
  have hb : b₁ = b₂ := by
    rcases Finset.mem_insert.mp (hval ▸ Finset.mem_insert_self _ _) with h1 | h1
    · exact h1
    · exact (hb₁ (Finset.mem_of_mem_erase h1)).elim
  have ha : a₁ = a₂ := by
    have hnot1 : a₁ ∉ insert b₁ (v.1.erase a₁) := by
      simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and]
      exact ⟨fun h1 ↦ hb₁ (h1 ▸ ha₁), fun h1 _ ↦ h1 rfl⟩
    have hnot2 : a₁ ∉ insert b₂ (v.1.erase a₂) := hval ▸ hnot1
    simp only [Finset.mem_insert, Finset.mem_erase, not_or, not_and] at hnot2
    by_contra hne
    exact hnot2.2 hne ha₁
  exact ⟨ha, hb⟩

private lemma exists_swapVertex_of_adj {n k : ℕ} {v w : JohnsonVertex n k}
    (hadj : (SimpleGraph.johnsonGraph (Fin n) k).Adj v w) :
    ∃ (a : Fin n) (ha : a ∈ v.1) (b : Fin n) (hb : b ∉ v.1), w = swapVertex v a ha b hb := by
  rw [SimpleGraph.johnsonGraph_adj] at hadj
  have h1 := Finset.card_sdiff_add_card_inter v.1 w.1
  have h2 := Finset.card_sdiff_add_card_inter w.1 v.1
  rw [v.2] at h1
  rw [w.2, Finset.inter_comm w.1 v.1] at h2
  obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp (by omega : (v.1 \ w.1).card = 1)
  obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp (by omega : (w.1 \ v.1).card = 1)
  obtain ⟨hav, haw⟩ := Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)
  obtain ⟨hbw, hbv⟩ := Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)
  refine ⟨a, hav, b, hbv, Subtype.ext ?_⟩
  ext x
  simp only [swapVertex, Finset.mem_insert, Finset.mem_erase]
  refine ⟨fun hxw ↦ ?_, fun h ↦ ?_⟩
  · by_cases hxv : x ∈ v.1
    · exact Or.inr ⟨fun hxa ↦ haw (hxa ▸ hxw), hxv⟩
    · exact Or.inl (Finset.mem_singleton.mp (hb_eq ▸ Finset.mem_sdiff.mpr ⟨hxw, hxv⟩))
  · rcases h with rfl | ⟨hxa, hxv⟩
    · exact hbw
    · by_contra hxw
      exact hxa (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_sdiff.mpr ⟨hxv, hxw⟩))

private lemma card_swapVertex_inter {n k : ℕ} (vStar v : JohnsonVertex n k)
    {a : Fin n} (ha : a ∈ v.1) {b : Fin n} (hb : b ∉ v.1) :
    ((swapVertex v a ha b hb).1 ∩ vStar.1).card =
      (v.1 ∩ vStar.1).card + (if b ∈ vStar.1 then 1 else 0) - (if a ∈ vStar.1 then 1 else 0) := by
  have hnot_b : b ∉ (v.1.erase a) ∩ vStar.1 :=
    fun h ↦ hb (Finset.mem_of_mem_erase (Finset.mem_inter.mp h).1)
  have h1 : (swapVertex v a ha b hb).1 ∩ vStar.1 =
      if b ∈ vStar.1 then insert b ((v.1.erase a) ∩ vStar.1) else (v.1.erase a) ∩ vStar.1 := by
    split_ifs with hbs
    · ext x; simp only [swapVertex, Finset.mem_inter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | h, hxv⟩; exacts [Or.inl rfl, Or.inr ⟨h, hxv⟩],
        by rintro (rfl | ⟨h, hxv⟩); exacts [⟨Or.inl rfl, hbs⟩, ⟨Or.inr h, hxv⟩]⟩
    · ext x; simp only [swapVertex, Finset.mem_inter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | h, hxv⟩; exacts [(hbs hxv).elim, ⟨h, hxv⟩],
        fun ⟨h, hxv⟩ ↦ ⟨Or.inr h, hxv⟩⟩
  have h2 : (v.1.erase a) ∩ vStar.1 = (v.1 ∩ vStar.1).erase a := by
    ext x; simp only [Finset.mem_inter, Finset.mem_erase]; tauto
  rw [h1]
  by_cases hbs : b ∈ vStar.1 <;> by_cases has : a ∈ vStar.1 <;> simp only [hbs, has, ↓reduceIte]
  · rw [Finset.card_insert_of_notMem hnot_b, h2,
      Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨ha, has⟩)]
    have hpos : 0 < (v.1 ∩ vStar.1).card := Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨ha, has⟩⟩
    omega
  · rw [Finset.card_insert_of_notMem hnot_b, h2,
      Finset.erase_eq_of_notMem (fun h ↦ has (Finset.mem_inter.mp h).2)]
    omega
  · rw [h2, Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨ha, has⟩)]
    omega
  · rw [h2, Finset.erase_eq_of_notMem (fun h ↦ has (Finset.mem_inter.mp h).2)]
    omega

/-- Any vertex $v \in X_j$ ($1 \le j \le k$) has $c_j = j^2$ neighbors in $X_{j-1}$. -/
theorem card_neighbors_in_prev_shell {n k j : ℕ} (vStar v : JohnsonVertex n k)
    (hj1 : 1 ≤ j) (hjk : j ≤ k) (hv : v ∈ shellJ n k vStar j) :
    (Finset.univ.filter fun w ↦
      (SimpleGraph.johnsonGraph (Fin n) k).Adj v w ∧ w ∈ shellJ n k vStar (j - 1)).card =
        johnsonC j := by
  rw [mem_shellJ_iff] at hv
  have hsd := Finset.card_sdiff_add_card_inter v.1 vStar.1
  have hsd' := Finset.card_sdiff_add_card_inter vStar.1 v.1
  rw [v.2, hv] at hsd
  rw [vStar.2, Finset.inter_comm vStar.1 v.1, hv] at hsd'
  let S := (v.1 \ vStar.1) ×ˢ (vStar.1 \ v.1)
  have hcardS : S.card = johnsonC j := by
    have h1 : (v.1 \ vStar.1).card = j := by omega
    have h2 : (vStar.1 \ v.1).card = j := by omega
    dsimp only [S]
    rw [Finset.card_product, h1, h2, johnsonC, sq]
  rw [← hcardS]
  refine (Finset.card_bij
    (fun p hp ↦ swapVertex v p.1 (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).1).1
      p.2 (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun w hw ↦ ?_)).symm
  · rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    rcases Finset.mem_sdiff.mp ha with ⟨hav, hanvs⟩
    rcases Finset.mem_sdiff.mp hb with ⟨hbvs, hbv⟩
    rw [Finset.mem_filter, mem_shellJ_iff, card_swapVertex_inter]
    refine ⟨Finset.mem_univ _, adj_swapVertex v hav hbv, ?_⟩
    simp only [hbvs, ↓reduceIte, hanvs, hv]
    omega
  · rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
    obtain ⟨ha, hb⟩ := swapVertex_injective v (Finset.mem_sdiff.mp ha₁).1
      (Finset.mem_sdiff.mp hb₁).2 (Finset.mem_sdiff.mp ha₂).1 (Finset.mem_sdiff.mp hb₂).2 h
    exact Prod.ext ha hb
  · rw [Finset.mem_filter, mem_shellJ_iff] at hw
    obtain ⟨_, hadj, hw_card⟩ := hw
    obtain ⟨a, hav, b, hbv, rfl⟩ := exists_swapVertex_of_adj hadj
    rw [card_swapVertex_inter, hv] at hw_card
    have has : a ∉ vStar.1 := by
      intro ha_in
      by_cases hb_in : b ∈ vStar.1
      · simp only [ha_in, hb_in, ↓reduceIte] at hw_card; omega
      · simp only [ha_in, hb_in, ↓reduceIte] at hw_card; omega
    have hbs : b ∈ vStar.1 := by
      by_contra hb_in
      simp only [has, hb_in, ↓reduceIte] at hw_card; omega
    exact ⟨(a, b), Finset.mem_product.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hav, has⟩, Finset.mem_sdiff.mpr ⟨hbs, hbv⟩⟩, rfl⟩

private lemma card_sdiff_univ_sdiff {n k j : ℕ} (vStar v : JohnsonVertex n k)
    (hjk : j ≤ k) (hv : (v.1 ∩ vStar.1).card = k - j) :
    ((Finset.univ \ vStar.1) \ v.1).card = n - k - j ∧ k + j ≤ n := by
  have hunion := Finset.card_union_add_card_inter v.1 vStar.1
  rw [v.2, vStar.2, hv] at hunion
  have huniv : (v.1 ∪ vStar.1).card ≤ n :=
    (v.1 ∪ vStar.1).card_le_univ.trans_eq (Fintype.card_fin n)
  have heq : (Finset.univ \ vStar.1) \ v.1 = Finset.univ \ (vStar.1 ∪ v.1) := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, not_or]
  rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin, Finset.union_comm]
  exact ⟨by omega, by omega⟩

/-- Any vertex $v \in X_j$ ($j \le k$) has $a_j = j(n - 2j)$ neighbors in the same shell $X_j$. -/
theorem card_neighbors_in_same_shell {n k j : ℕ} (vStar v : JohnsonVertex n k)
    (hjk : j ≤ k) (hv : v ∈ shellJ n k vStar j) :
    (Finset.univ.filter fun w ↦
      (SimpleGraph.johnsonGraph (Fin n) k).Adj v w ∧ w ∈ shellJ n k vStar j).card =
        johnsonA n j := by
  rw [mem_shellJ_iff] at hv
  obtain ⟨hcomp_card, hkj_n⟩ := card_sdiff_univ_sdiff vStar v hjk hv
  have hsd1 := Finset.card_sdiff_add_card_inter v.1 vStar.1
  have hsd2 := Finset.card_sdiff_add_card_inter vStar.1 v.1
  rw [v.2, hv] at hsd1
  rw [vStar.2, Finset.inter_comm vStar.1 v.1, hv] at hsd2
  let S₁ := (v.1 ∩ vStar.1) ×ˢ (vStar.1 \ v.1)
  let S₂ := (v.1 \ vStar.1) ×ˢ ((Finset.univ \ vStar.1) \ v.1)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun p hp1 hp2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_product.mp hp2).1).2
      (Finset.mem_inter.mp (Finset.mem_product.mp hp1).1).2
  have hcardS : (S₁ ∪ S₂).card = johnsonA n j := by
    rw [Finset.card_union_of_disjoint hdisj]
    dsimp only [S₁, S₂]
    rw [Finset.card_product, Finset.card_product, hv, hcomp_card, johnsonA]
    have h1 : (vStar.1 \ v.1).card = j := by omega
    have h2 : (v.1 \ vStar.1).card = j := by omega
    rw [h1, h2]
    zify [hjk, show 2 * j ≤ n by omega, show j ≤ n - k by omega, show k ≤ n by omega]
    ring
  rw [← hcardS]
  have hmemS (p : Fin n × Fin n) (hp : p ∈ S₁ ∪ S₂) : p.1 ∈ v.1 ∧ p.2 ∉ v.1 := by
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_product.mp hp1 with ⟨ha, hb⟩
      exact ⟨(Finset.mem_inter.mp ha).1, (Finset.mem_sdiff.mp hb).2⟩
    · rcases Finset.mem_product.mp hp2 with ⟨ha, hb⟩
      exact ⟨(Finset.mem_sdiff.mp ha).1, (Finset.mem_sdiff.mp hb).2⟩
  refine (Finset.card_bij (fun p hp ↦ swapVertex v p.1 (hmemS p hp).1 p.2 (hmemS p hp).2)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun w hw ↦ ?_)).symm
  · rw [Finset.mem_filter, mem_shellJ_iff, card_swapVertex_inter, hv]
    refine ⟨Finset.mem_univ _, adj_swapVertex v (hmemS p hp).1 (hmemS p hp).2, ?_⟩
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · rcases Finset.mem_product.mp hp1 with ⟨ha, hb⟩
      have has : p.1 ∈ vStar.1 := (Finset.mem_inter.mp ha).2
      have hbs : p.2 ∈ vStar.1 := (Finset.mem_sdiff.mp hb).1
      simp only [hbs, ↓reduceIte, has]; omega
    · rcases Finset.mem_product.mp hp2 with ⟨ha, hb⟩
      have has : p.1 ∉ vStar.1 := (Finset.mem_sdiff.mp ha).2
      have hbs : p.2 ∉ vStar.1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
      simp only [hbs, ↓reduceIte, has]; omega
  · obtain ⟨ha, hb⟩ := swapVertex_injective v (hmemS p₁ hp₁).1 (hmemS p₁ hp₁).2
      (hmemS p₂ hp₂).1 (hmemS p₂ hp₂).2 h
    exact Prod.ext ha hb
  · rw [Finset.mem_filter, mem_shellJ_iff] at hw
    obtain ⟨_, hadj, hw_card⟩ := hw
    obtain ⟨a, hav, b, hbv, rfl⟩ := exists_swapVertex_of_adj hadj
    rw [card_swapVertex_inter, hv] at hw_card
    by_cases ha_in : a ∈ vStar.1
    · have hpos : 0 < (v.1 ∩ vStar.1).card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr ⟨hav, ha_in⟩⟩
      have hbs : b ∈ vStar.1 := by
        by_contra hb_in
        simp only [ha_in, hb_in, ↓reduceIte] at hw_card; omega
      exact ⟨(a, b), Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr
        ⟨Finset.mem_inter.mpr ⟨hav, ha_in⟩, Finset.mem_sdiff.mpr ⟨hbs, hbv⟩⟩)), rfl⟩
    · have hbs : b ∉ vStar.1 := by
        intro hb_in
        simp only [ha_in, hb_in, ↓reduceIte] at hw_card; omega
      exact ⟨(a, b), Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hav, ha_in⟩, Finset.mem_sdiff.mpr
          ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbs⟩, hbv⟩⟩)), rfl⟩

/-- Any vertex $v \in X_j$ ($j < k$) has $b_j = (k - j)(n - k - j)$ neighbors in $X_{j+1}$. -/
theorem card_neighbors_in_next_shell {n k j : ℕ} (vStar v : JohnsonVertex n k)
    (hjk : j < k) (hv : v ∈ shellJ n k vStar j) :
    (Finset.univ.filter fun w ↦
      (SimpleGraph.johnsonGraph (Fin n) k).Adj v w ∧ w ∈ shellJ n k vStar (j + 1)).card =
        johnsonB n k j := by
  rw [mem_shellJ_iff] at hv
  let S := (v.1 ∩ vStar.1) ×ˢ ((Finset.univ \ vStar.1) \ v.1)
  have hcardS : S.card = johnsonB n k j := by
    dsimp only [S]
    rw [Finset.card_product, hv, (card_sdiff_univ_sdiff vStar v hjk.le hv).1, johnsonB]
  rw [← hcardS]
  refine (Finset.card_bij
    (fun p hp ↦ swapVertex v p.1 (Finset.mem_inter.mp (Finset.mem_product.mp hp).1).1
      p.2 (Finset.mem_sdiff.mp (Finset.mem_product.mp hp).2).2)
    (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun w hw ↦ ?_)).symm
  · rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have has : p.1 ∈ vStar.1 := (Finset.mem_inter.mp ha).2
    have hbs : p.2 ∉ vStar.1 := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb).1).2
    rw [Finset.mem_filter, mem_shellJ_iff, card_swapVertex_inter, hv]
    refine ⟨Finset.mem_univ _, adj_swapVertex v (Finset.mem_inter.mp ha).1
      (Finset.mem_sdiff.mp hb).2, ?_⟩
    simp only [hbs, ↓reduceIte, has]; omega
  · rcases Finset.mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
    rcases Finset.mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
    obtain ⟨ha, hb⟩ := swapVertex_injective v (Finset.mem_inter.mp ha₁).1
      (Finset.mem_sdiff.mp hb₁).2 (Finset.mem_inter.mp ha₂).1 (Finset.mem_sdiff.mp hb₂).2 h
    exact Prod.ext ha hb
  · rw [Finset.mem_filter, mem_shellJ_iff] at hw
    obtain ⟨_, hadj, hw_card⟩ := hw
    obtain ⟨a, hav, b, hbv, rfl⟩ := exists_swapVertex_of_adj hadj
    rw [card_swapVertex_inter, hv] at hw_card
    have has : a ∈ vStar.1 := by
      by_contra ha_in
      by_cases hb_in : b ∈ vStar.1
      · simp only [ha_in, hb_in, ↓reduceIte] at hw_card; omega
      · simp only [ha_in, hb_in, ↓reduceIte] at hw_card; omega
    have hbs : b ∉ vStar.1 := by
      intro hb_in
      simp only [has, hb_in, ↓reduceIte] at hw_card; omega
    exact ⟨(a, b), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hav, has⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hbs⟩, hbv⟩⟩, rfl⟩

/-! ### 3. Projected Random Walk Matrix $T$, Stationary Weights $\pi$, Detailed Balance, and $J$ -/

/-- The $(k + 1) \times (k + 1)$ projected random walk transition matrix $T$ on the distance
shells $\{0, 1, \dots, k\}$ of $J(n, k) \wedge_{v^*} S_m$. -/
noncomputable def projWalkMatrix (n k m : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.of fun j ℓ ↦
    if j.1 = 0 ∧ ℓ.1 = 1 then
      (k * (n - k) : ℝ) / ((k * (n - k) + m : ℕ) : ℝ)
    else if 1 ≤ j.1 ∧ ℓ.1 + 1 = j.1 then
      (johnsonC j.1 : ℝ) / (k * (n - k) : ℝ)
    else if 1 ≤ j.1 ∧ j = ℓ then
      (johnsonA n j.1 : ℝ) / (k * (n - k) : ℝ)
    else if 1 ≤ j.1 ∧ j.1 + 1 = ℓ.1 then
      (johnsonB n k j.1 : ℝ) / (k * (n - k) : ℝ)
    else 0

/-- Definitional expansion of `projWalkMatrix`. -/
theorem projWalkMatrix_def (n k m : ℕ) :
    projWalkMatrix n k m = Matrix.of fun j ℓ ↦
      if j.1 = 0 ∧ ℓ.1 = 1 then (k * (n - k) : ℝ) / ((k * (n - k) + m : ℕ) : ℝ)
      else if 1 ≤ j.1 ∧ ℓ.1 + 1 = j.1 then (johnsonC j.1 : ℝ) / (k * (n - k) : ℝ)
      else if 1 ≤ j.1 ∧ j = ℓ then (johnsonA n j.1 : ℝ) / (k * (n - k) : ℝ)
      else if 1 ≤ j.1 ∧ j.1 + 1 = ℓ.1 then (johnsonB n k j.1 : ℝ) / (k * (n - k) : ℝ)
      else 0 := rfl

/-- Entrywise evaluation of `projWalkMatrix`. -/
@[simp, grind =]
theorem projWalkMatrix_apply (n k m : ℕ) (j ℓ : Fin (k + 1)) :
    projWalkMatrix n k m j ℓ =
      if j.1 = 0 ∧ ℓ.1 = 1 then (k * (n - k) : ℝ) / ((k * (n - k) + m : ℕ) : ℝ)
      else if 1 ≤ j.1 ∧ ℓ.1 + 1 = j.1 then (johnsonC j.1 : ℝ) / (k * (n - k) : ℝ)
      else if 1 ≤ j.1 ∧ j = ℓ then (johnsonA n j.1 : ℝ) / (k * (n - k) : ℝ)
      else if 1 ≤ j.1 ∧ j.1 + 1 = ℓ.1 then (johnsonB n k j.1 : ℝ) / (k * (n - k) : ℝ)
      else 0 := rfl

/-- Unnormalized stationary weights on $\{0, 1, \dots, k\}$: $d + m$ at $j = 0$ and
$d \binom{k}{j}\binom{n - k}{j}$ for $1 \le j \le k$, where $d = k(n - k)$. -/
def unnormPiWeight (n k m : ℕ) (j : Fin (k + 1)) : ℝ :=
  if j.1 = 0 then ((k * (n - k) + m : ℕ) : ℝ)
  else (k * (n - k) : ℝ) * (Nat.choose k j.1 * Nat.choose (n - k) j.1 : ℝ)

/-- Definitional expansion of `unnormPiWeight`. -/
theorem unnormPiWeight_def (n k m : ℕ) (j : Fin (k + 1)) :
    unnormPiWeight n k m j =
      if j.1 = 0 then ((k * (n - k) + m : ℕ) : ℝ)
      else (k * (n - k) : ℝ) * (Nat.choose k j.1 * Nat.choose (n - k) j.1 : ℝ) := rfl

/-- Normalized stationary probability weights $\pi_j$ on $\{0, 1, \dots, k\}$. -/
noncomputable def normPiWeight (n k m : ℕ) (j : Fin (k + 1)) : ℝ :=
  unnormPiWeight n k m j / ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ)

/-- Definitional expansion of `normPiWeight`. -/
theorem normPiWeight_def (n k m : ℕ) (j : Fin (k + 1)) :
    normPiWeight n k m j =
      unnormPiWeight n k m j / ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := rfl

/-- Normalized stationary probability weight $\pi_{-1}$ of the star-leaf state $\ket{X_{-1}}$. -/
noncomputable def piStarLeafWeight (n k m : ℕ) : ℝ :=
  (m : ℝ) / ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ)

/-- Definitional expansion of `piStarLeafWeight`. -/
theorem piStarLeafWeight_def (n k m : ℕ) :
    piStarLeafWeight n k m =
      (m : ℝ) / ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := rfl

/-- Total probability normalization $\pi_{-1} + \sum_{j=0}^{k} \pi_j = 1$ for $k \le n$
and $1 \le m$. -/
theorem piStarLeafWeight_add_sum_normPiWeight {n k m : ℕ} (hkn : k ≤ n) (hm : 1 ≤ m) :
    piStarLeafWeight n k m + ∑ j : Fin (k + 1), normPiWeight n k m j = 1 := by
  let Z : ℕ := 2 * m + k * (n - k) * Nat.choose n k
  have hZ_pos : (0 : ℝ) < Z := by
    have hZ_nat : 0 < Z := by dsimp only [Z]; omega
    exact Nat.cast_pos.mpr hZ_nat
  have hsum : (∑ j : Fin (k + 1), unnormPiWeight n k m j) =
      ((m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) := by
    rw [Fin.sum_univ_succ]
    have h0 : unnormPiWeight n k m 0 = ((k * (n - k) + m : ℕ) : ℝ) := by
      simp [unnormPiWeight]
    have hsucc : (∑ j : Fin k, unnormPiWeight n k m j.succ) =
        (k * (n - k) : ℝ) * ∑ j : Fin k,
          (Nat.choose k (j.1 + 1) * Nat.choose (n - k) (j.1 + 1) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [unnormPiWeight]
    have hvand : (Nat.choose k 0 * Nat.choose (n - k) 0 : ℝ) +
        ∑ j : Fin k, (Nat.choose k (j.1 + 1) * Nat.choose (n - k) (j.1 + 1) : ℝ) =
          (Nat.choose n k : ℝ) := by
      have hnat := congrArg (Nat.cast (R := ℝ)) (sum_card_shellJ hkn)
      rw [Finset.sum_range_succ'] at hnat
      push_cast at hnat
      rw [← Fin.sum_univ_eq_sum_range (fun x ↦
        (Nat.choose k (x + 1) : ℝ) * (Nat.choose (n - k) (x + 1) : ℝ)), add_comm] at hnat
      exact hnat
    rw [h0, hsucc]
    have h0' : (Nat.choose k 0 * Nat.choose (n - k) 0 : ℝ) = 1 := by simp
    push_cast
    rw [Nat.cast_sub hkn]
    calc ((k : ℝ) * ((n : ℝ) - (k : ℝ)) + (m : ℝ)) +
          (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
            ∑ j : Fin k, (Nat.choose k (j.1 + 1) : ℝ) * (Nat.choose (n - k) (j.1 + 1) : ℝ)
        = (m : ℝ) + (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
            ((Nat.choose k 0 * Nat.choose (n - k) 0 : ℝ) +
              ∑ j : Fin k, (Nat.choose k (j.1 + 1) : ℝ) * (Nat.choose (n - k) (j.1 + 1) : ℝ)) := by
            rw [h0']; ring
      _ = (m : ℝ) + (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (Nat.choose n k : ℝ) := by rw [hvand]
  simp only [piStarLeafWeight, normPiWeight, div_eq_mul_inv, ← Finset.sum_mul, hsum, ← add_mul]
  have hnum : (m : ℝ) + ((m + k * (n - k) * Nat.choose n k : ℕ) : ℝ) = (Z : ℝ) := by
    dsimp only [Z]; push_cast; ring
  rw [hnum, mul_inv_cancel₀ hZ_pos.ne']

/-- Positivity of the unnormalized stationary weight `unnormPiWeight` for $1 \le k$ and
$2k + 1 \le n$. -/
theorem unnormPiWeight_pos {n k : ℕ} (m : ℕ) (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (j : Fin (k + 1)) : 0 < unnormPiWeight n k m j := by
  have hd : 0 < k * (n - k) := Nat.mul_pos (by omega) (by omega)
  have hd_real : (0 : ℝ) < (k * (n - k) : ℝ) := by
    rw [← Nat.cast_sub (by omega), ← Nat.cast_mul]; exact Nat.cast_pos.mpr hd
  dsimp only [unnormPiWeight]
  split_ifs with hj
  · exact Nat.cast_pos.mpr (by omega)
  · exact mul_pos hd_real
      (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
        (Nat.cast_pos.mpr (Nat.choose_pos (by omega))))

/-- Detailed balance condition $T_{j, j+1} \pi_j = T_{j+1, j} \pi_{j+1}$ for $0 \le j < k$. -/
theorem detailedBalance_projWalkMatrix {n k : ℕ} (m : ℕ) (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n)
    (j : ℕ) (hj : j < k) :
    projWalkMatrix n k m ⟨j, by omega⟩ ⟨j + 1, by omega⟩ *
      unnormPiWeight n k m ⟨j, by omega⟩ =
    projWalkMatrix n k m ⟨j + 1, by omega⟩ ⟨j, by omega⟩ *
      unnormPiWeight n k m ⟨j + 1, by omega⟩ := by
  have hd_pos : (0 : ℝ) < (k * (n - k) : ℝ) := by
    rw [← Nat.cast_sub (by omega), ← Nat.cast_mul]
    exact Nat.cast_pos.mpr (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < n - k))
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have hdm_pos : (0 : ℝ) < ((k * (n - k) + m : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by have := Nat.mul_pos (by omega : 0 < k) (by omega : 0 < n - k); omega)
    have hL1 : projWalkMatrix n k m ⟨0, by omega⟩ ⟨1, by omega⟩ =
        (k * (n - k) : ℝ) / ((k * (n - k) + m : ℕ) : ℝ) := by simp [projWalkMatrix_apply]
    have hL2 : unnormPiWeight n k m ⟨0, by omega⟩ = ((k * (n - k) + m : ℕ) : ℝ) := by
      simp [unnormPiWeight]
    have hR1 : projWalkMatrix n k m ⟨1, by omega⟩ ⟨0, by omega⟩ =
        (johnsonC 1 : ℝ) / (k * (n - k) : ℝ) := by simp [projWalkMatrix_apply]
    have hR2 : unnormPiWeight n k m ⟨1, by omega⟩ =
        (k * (n - k) : ℝ) * (Nat.choose k 1 * Nat.choose (n - k) 1 : ℝ) := by
      simp [unnormPiWeight]
    rw [hL1, hL2, hR1, hR2, div_mul_cancel₀ _ hdm_pos.ne',
      div_mul_eq_mul_div, mul_comm (johnsonC 1 : ℝ), mul_assoc, mul_div_cancel_left₀ _ hd_pos.ne']
    simp [johnsonC, Nat.cast_sub (by omega : k ≤ n)]
  · have hj0 : j ≠ 0 := by omega
    have hL1 : projWalkMatrix n k m ⟨j, by omega⟩ ⟨j + 1, by omega⟩ =
        (johnsonB n k j : ℝ) / (k * (n - k) : ℝ) := by
      simp only [projWalkMatrix_apply, hj0, false_and, ↓reduceIte]
      split_ifs with h1 h2 h3
      · omega
      · simp only [Fin.mk.injEq] at h2
        omega
      · rfl
      · exact absurd ⟨hj1, trivial⟩ h3
    have hL2 : unnormPiWeight n k m ⟨j, by omega⟩ =
        (k * (n - k) : ℝ) * (Nat.choose k j * Nat.choose (n - k) j : ℝ) := by
      simp [unnormPiWeight, hj0]
    have hR1 : projWalkMatrix n k m ⟨j + 1, by omega⟩ ⟨j, by omega⟩ =
        (johnsonC (j + 1) : ℝ) / (k * (n - k) : ℝ) := by
      simp [projWalkMatrix_apply]
    have hR2 : unnormPiWeight n k m ⟨j + 1, by omega⟩ =
        (k * (n - k) : ℝ) * (Nat.choose k (j + 1) * Nat.choose (n - k) (j + 1) : ℝ) := by
      simp [unnormPiWeight]
    rw [hL1, hL2, hR1, hR2, div_mul_eq_mul_div, mul_comm (johnsonB n k j : ℝ),
      mul_assoc (k * (n - k) : ℝ), mul_div_cancel_left₀ _ hd_pos.ne',
      div_mul_eq_mul_div, mul_comm (johnsonC (j + 1) : ℝ),
      mul_assoc (k * (n - k) : ℝ), mul_div_cancel_left₀ _ hd_pos.ne']
    have hnat : ((johnsonB n k j * (Nat.choose k j * Nat.choose (n - k) j) : ℕ) : ℝ) =
        ((johnsonC (j + 1) * (Nat.choose k (j + 1) * Nat.choose (n - k) (j + 1)) : ℕ) : ℝ) :=
      congrArg Nat.cast (johnsonB_mul_card_shell_eq_johnsonC_mul_card_shell n k j)
    push_cast at hnat
    linarith

private lemma detailedBalance_projWalkMatrix_all {n k : ℕ} (m : ℕ) (hk : 1 ≤ k)
    (h2k : 2 * k + 1 ≤ n) (i l : Fin (k + 1)) :
    projWalkMatrix n k m i l * unnormPiWeight n k m i =
      projWalkMatrix n k m l i * unnormPiWeight n k m l := by
  by_cases hil : i = l
  · subst hil; rfl
  · by_cases hsucc : i.1 + 1 = l.1
    · have hl : l = ⟨i.1 + 1, by omega⟩ := Fin.ext hsucc.symm
      rw [hl]
      exact detailedBalance_projWalkMatrix m hk h2k i.1 (by omega)
    · by_cases hpred : l.1 + 1 = i.1
      · have hi : i = ⟨l.1 + 1, by omega⟩ := Fin.ext hpred.symm
        rw [hi]
        exact (detailedBalance_projWalkMatrix m hk h2k l.1 (by omega)).symm
      · have hzero1 : projWalkMatrix n k m i l = 0 := by
          simp only [projWalkMatrix_apply]
          split_ifs with h1 h2 h3 h4 <;> simp_all
        have hzero2 : projWalkMatrix n k m l i = 0 := by
          simp only [projWalkMatrix_apply]
          split_ifs with h1 h2 h3 h4 <;> simp_all
        rw [hzero1, hzero2, zero_mul, zero_mul]

/-- The symmetrized transition matrix $J = D_\pi^{1/2} T D_\pi^{-1/2}$. -/
noncomputable def symWalkMatrix (n k m : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
  Matrix.diagonal (fun j ↦ Real.sqrt (unnormPiWeight n k m j)) *
    projWalkMatrix n k m *
    Matrix.diagonal (fun j ↦ (Real.sqrt (unnormPiWeight n k m j))⁻¹)

/-- Definitional expansion of `symWalkMatrix`. -/
theorem symWalkMatrix_def (n k m : ℕ) :
    symWalkMatrix n k m =
      Matrix.diagonal (fun j ↦ Real.sqrt (unnormPiWeight n k m j)) *
        projWalkMatrix n k m *
        Matrix.diagonal (fun j ↦ (Real.sqrt (unnormPiWeight n k m j))⁻¹) := rfl

/-- Entrywise formula for `symWalkMatrix`. -/
@[simp, grind =]
theorem symWalkMatrix_apply (n k m : ℕ) (i l : Fin (k + 1)) :
    symWalkMatrix n k m i l =
      Real.sqrt (unnormPiWeight n k m i) * projWalkMatrix n k m i l *
        (Real.sqrt (unnormPiWeight n k m l))⁻¹ := by
  simp only [symWalkMatrix, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']

/-- Scale invariance of $J = D_\pi^{1/2} T D_\pi^{-1/2}$: the matrix defined via `unnormPiWeight`
coincides with the matrix defined via normalized probabilities `normPiWeight` whenever $1 \le m$. -/
theorem symWalkMatrix_eq_normPi {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) (hm : 1 ≤ m) :
    symWalkMatrix n k m =
      Matrix.diagonal (fun j ↦ Real.sqrt (normPiWeight n k m j)) *
        projWalkMatrix n k m *
        Matrix.diagonal (fun j ↦ (Real.sqrt (normPiWeight n k m j))⁻¹) := by
  let Z : ℝ := ((2 * m + k * (n - k) * Nat.choose n k : ℕ) : ℝ)
  have hZ : 0 < Z := Nat.cast_pos.mpr (by omega)
  have hsqrtZ : 0 < Real.sqrt Z := Real.sqrt_pos.mpr hZ
  ext i l
  simp only [symWalkMatrix_apply, normPiWeight, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
    zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq']
  rw [Real.sqrt_div (unnormPiWeight_pos m hk h2k i).le,
    Real.sqrt_div (unnormPiWeight_pos m hk h2k l).le, inv_div]
  field_simp [hsqrtZ.ne']

/-- The symmetrized matrix $J = D_\pi^{1/2} T D_\pi^{-1/2}$ is real symmetric. -/
theorem isSymm_symWalkMatrix {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) :
    (symWalkMatrix n k m).IsSymm := by
  ext i l
  rw [Matrix.transpose_apply, symWalkMatrix_apply, symWalkMatrix_apply]
  have hi_pos := unnormPiWeight_pos m hk h2k i
  have hl_pos := unnormPiWeight_pos m hk h2k l
  have hi : 0 < Real.sqrt (unnormPiWeight n k m i) := Real.sqrt_pos.mpr hi_pos
  have hl : 0 < Real.sqrt (unnormPiWeight n k m l) := Real.sqrt_pos.mpr hl_pos
  have hdb := detailedBalance_projWalkMatrix_all m hk h2k l i
  field_simp [hi.ne', hl.ne']
  calc Real.sqrt (unnormPiWeight n k m l) ^ 2 * projWalkMatrix n k m l i
      = projWalkMatrix n k m l i * unnormPiWeight n k m l := by
          rw [Real.sq_sqrt hl_pos.le, mul_comm]
    _ = projWalkMatrix n k m i l * unnormPiWeight n k m i := hdb
    _ = Real.sqrt (unnormPiWeight n k m i) ^ 2 * projWalkMatrix n k m i l := by
          rw [Real.sq_sqrt hi_pos.le, mul_comm]

/-- The symmetrized matrix $J = D_\pi^{1/2} T D_\pi^{-1/2}$ is Hermitian. -/
theorem isHermitian_symWalkMatrix {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) :
    (symWalkMatrix n k m).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_symWalkMatrix hk h2k).eq]

/-! ### 4. Isospectrality and Eigenvector Correspondence Between $T$ and $J$ -/

private lemma diagSqrtPi_inv_mul_self {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) :
    Matrix.diagonal (fun j : Fin (k + 1) ↦ (Real.sqrt (unnormPiWeight n k m j))⁻¹) *
      Matrix.diagonal (fun j : Fin (k + 1) ↦ Real.sqrt (unnormPiWeight n k m j)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
  exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (unnormPiWeight_pos m hk h2k j)).ne'

/-- Isospectrality of $T$ and $J$: $T$ and $J = D_\pi^{1/2} T D_\pi^{-1/2}$ have the same
characteristic polynomial. -/
theorem charpoly_projWalkMatrix_eq_symWalkMatrix {n k m : ℕ} (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) :
    (projWalkMatrix n k m).charpoly = (symWalkMatrix n k m).charpoly := by
  let D := Matrix.diagonal (fun j : Fin (k + 1) ↦ Real.sqrt (unnormPiWeight n k m j))
  let Dinv := Matrix.diagonal (fun j : Fin (k + 1) ↦ (Real.sqrt (unnormPiWeight n k m j))⁻¹)
  calc (projWalkMatrix n k m).charpoly
      = ((Dinv * D) * projWalkMatrix n k m).charpoly := by
          rw [diagSqrtPi_inv_mul_self hk h2k, Matrix.one_mul]
    _ = (Dinv * (D * projWalkMatrix n k m)).charpoly := by rw [Matrix.mul_assoc]
    _ = ((D * projWalkMatrix n k m) * Dinv).charpoly := Matrix.charpoly_mul_comm _ _
    _ = (symWalkMatrix n k m).charpoly := rfl

private lemma mulVec_conj_iff_of_inv_mul {R : Type*} [CommRing R] {m : ℕ}
    (D Dinv A : Matrix (Fin m) (Fin m) R) (hinv : Dinv * D = 1)
    (μ : R) (x : Fin m → R) :
    A *ᵥ x = μ • x ↔ (D * A * Dinv) *ᵥ (D *ᵥ x) = μ • (D *ᵥ x) := by
  have hDinvD : Dinv *ᵥ (D *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (D * A * Dinv) *ᵥ (D *ᵥ x)
        = D *ᵥ (A *ᵥ (Dinv *ᵥ (D *ᵥ x))) := by simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = D *ᵥ (A *ᵥ x) := by rw [hDinvD]
      _ = D *ᵥ (μ • x) := by rw [h]
      _ = μ • (D *ᵥ x) := Matrix.mulVec_smul _ _ _
  · calc A *ᵥ x
        = (Dinv * D) *ᵥ (A *ᵥ (Dinv *ᵥ (D *ᵥ x))) := by rw [hinv, Matrix.one_mulVec, hDinvD]
      _ = Dinv *ᵥ ((D * A * Dinv) *ᵥ (D *ᵥ x)) := by
            simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
      _ = Dinv *ᵥ (μ • (D *ᵥ x)) := by rw [h]
      _ = μ • (Dinv *ᵥ (D *ᵥ x)) := Matrix.mulVec_smul _ _ _
      _ = μ • x := by rw [hDinvD]

/-- Real eigenvector correspondence between $T$ and $J$: $T x = \mu x$ if and only if
$J (D_\pi^{1/2} x) = \mu (D_\pi^{1/2} x)$. -/
theorem projWalkMatrix_mulVec_iff_symWalkMatrix_mulVec {n k m : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) (μ : ℝ) (x : Fin (k + 1) → ℝ) :
    projWalkMatrix n k m *ᵥ x = μ • x ↔
      symWalkMatrix n k m *ᵥ (fun j ↦ Real.sqrt (unnormPiWeight n k m j) * x j) =
        μ • (fun j ↦ Real.sqrt (unnormPiWeight n k m j) * x j) := by
  let D := Matrix.diagonal (fun j : Fin (k + 1) ↦ Real.sqrt (unnormPiWeight n k m j))
  let Dinv := Matrix.diagonal (fun j : Fin (k + 1) ↦ (Real.sqrt (unnormPiWeight n k m j))⁻¹)
  have hDx : D *ᵥ x = fun j ↦ Real.sqrt (unnormPiWeight n k m j) * x j :=
    funext fun j ↦ Matrix.mulVec_diagonal _ _ j
  rw [← hDx]
  exact mulVec_conj_iff_of_inv_mul D Dinv (projWalkMatrix n k m)
    (diagSqrtPi_inv_mul_self hk h2k) μ x

/-- Complexified eigenvector correspondence between $T$ and $J$: $T x = \mu x$ over $\mathbb{C}$
if and only if $J (D_\pi^{1/2} x) = \mu (D_\pi^{1/2} x)$. -/
theorem projWalkMatrix_map_mulVec_iff_symWalkMatrix_map_mulVec {n k m : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k + 1 ≤ n) (μ : ℂ) (x : Fin (k + 1) → ℂ) :
    (projWalkMatrix n k m).map Complex.ofReal *ᵥ x = μ • x ↔
      (symWalkMatrix n k m).map Complex.ofReal *ᵥ
        (fun j ↦ (Real.sqrt (unnormPiWeight n k m j) : ℂ) * x j) =
        μ • (fun j ↦ (Real.sqrt (unnormPiWeight n k m j) : ℂ) * x j) := by
  let D := Matrix.diagonal (fun j : Fin (k + 1) ↦ (Real.sqrt (unnormPiWeight n k m j) : ℂ))
  let Dinv := Matrix.diagonal (fun j : Fin (k + 1) ↦ ((Real.sqrt (unnormPiWeight n k m j))⁻¹ : ℂ))
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun j ↦ ?_)
    exact_mod_cast inv_mul_cancel₀ (Real.sqrt_pos.mpr (unnormPiWeight_pos m hk h2k j)).ne'
  have hJ : (symWalkMatrix n k m).map Complex.ofReal =
      D * (projWalkMatrix n k m).map Complex.ofReal * Dinv := by
    ext i l
    simp only [D, Dinv, Matrix.map_apply, symWalkMatrix_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq', Complex.ofReal_mul, Complex.ofReal_inv]
  have hDx : D *ᵥ x = fun j ↦ (Real.sqrt (unnormPiWeight n k m j) : ℂ) * x j :=
    funext fun j ↦ Matrix.mulVec_diagonal _ _ j
  rw [← hDx, hJ]
  exact mulVec_conj_iff_of_inv_mul D Dinv ((projWalkMatrix n k m).map Complex.ofReal) hDinvD μ x

/-- Counterexample to the single-$m$ normalization $C_\pi = m / (m + |A_J|)$ written at line 459 of
`arXiv:2411.01468v1`: at $n = 3, k = 1, m = 1$ on $J(3, 1) \wedge_{v^*} S_1$, the unnormalized
stationary weight sum is $1 + \sum_{j=0}^1 \tilde{\pi}_j = 8 \ne 7 = 1 + |A_J|/m$. -/
theorem not_unnormPiWeight_sum_with_single_m :
    (1 : ℝ) + ∑ j : Fin 2, unnormPiWeight 3 1 1 j ≠
      1 + ((1 * (3 - 1) * Nat.choose 3 1 : ℕ) : ℝ) / 1 := by
  simp [Fin.sum_univ_two, unnormPiWeight]
  norm_num

/-- Counterexample to the unshifted detailed-balance index $q_0 \tilde{\pi}_0 = p_0 \tilde{\pi}_1$
written at `\eqref{eq: DBC}` (line 463 of `arXiv:2411.01468v1`): at $n = 3, k = 1, m = 1$,
$q_0 \tilde{\pi}_0 = 2/3 \ne 0 = p_0 \tilde{\pi}_1$. -/
theorem not_detailedBalance_unshifted_index :
    projWalkMatrix 3 1 1 1 0 * unnormPiWeight 3 1 1 0 ≠
      projWalkMatrix 3 1 1 0 1 * unnormPiWeight 3 1 1 1 := by
  simp [projWalkMatrix, unnormPiWeight, johnsonB, johnsonC]
  norm_num

end Papers.arxiv_2411_01468
