module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunku Park, Antoine Vigneron, "Embeddings
   and near-neighbor searching with constant additive error for hyperbolic spaces",
   arXiv:2402.14604, https://arxiv.org/abs/2402.14604. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14604.ApproximateVoronoiCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples to Literal Lemmas `lem:adj1` and `lem:adj2` (`arXiv:2402.14604`, Section 8)

This module proves unconditional, standard-axiom counterexamples to the literal statements of
Lemmas `lem:adj1` (`main.tex:1091-1095`) and `lem:adj2` (`main.tex:1118-1122`), which use outer
quadtree boxes $\mathcal{C}_x(\nu)$ instead of compressed regions $\mathrm{rg}(\nu)$:
- `lem_adj1_literal_counterexample`: for every $k \in \mathbb{N}$, constructs a nonempty point set
  $P \subset \mathcal{D}^2$ satisfying $x(P) \subset [1/4, 1/2]$, its minimal compressed quadtree
  $\mathcal{T}$, its exact refinement $\mathcal{T}'$ (`main.tex:1071-1078`), and a leaf cell $\nu'$
  of $\mathcal{T}'$ with at least $k$ distinct compressed nodes $\nu$ of $\mathcal{T}$ whose outer
  boxes $\mathcal{C}_x(\nu)$ are adjacent to $\mathcal{C}_x(\nu')$.
- `lem_adj2_literal_counterexample`: for every $k \in \mathbb{N}$, constructs
  $P \subset \mathcal{D}^2$ with $x(P) \subset [1/4, 1/2]$, its minimal compressed quadtree
  $\mathcal{T}$, its exact refinement $\mathcal{T}'$, and a compressed node $\nu'$ of
  $\mathcal{T}'$ with at least $k$ distinct nodes $\nu$ that are compressed in **both**
  $\mathcal{T}$ and $\mathcal{T}'$ whose outer boxes $\mathcal{C}_x(\nu)$ are adjacent to
  $\mathrm{rg}(\nu')$.

The sharp repairs replacing $\mathcal{C}_x(\nu)$ with $\mathrm{rg}(\nu)$ (`T.geomRegion ν`)
for $\nu \in \mathcal{T}$ are proved in `ApproximateVoronoiCore.lean`
(`card_compressed_geomRegion_adj_leaf_le` and `card_compressed_geomRegion_adj_compressed_le`).
-/

public section

namespace Papers.arxiv_2402_14604

open Cslib.Algorithms.Lean

/-! ### Shared `𝒟^2` counterexample gadgets inside `[1/4, 1/2]` -/

/-- Counterexample point `p_j = [3/8, 3/8 + 2^{-3j-4}]` in `𝒟^2` (`j : ℕ`). -/
private def cePt (j : ℕ) : DiscPoint 2 :=
  { coord := fun _ => (3 * 2 ^ (3 * j + 1) : ℤ)
    level := -((3 * j + 4 : ℕ) : ℤ) }

/-- Left neighbor `w_j = [3/8 - 2^{-3j-4}, 3/8]` of `cePt j` in `𝒟^2`. -/
private def ceLeft (j : ℕ) : DiscPoint 2 :=
  { coord := fun _ => (3 * 2 ^ (3 * j + 1) - 1 : ℤ)
    level := -((3 * j + 4 : ℕ) : ℤ) }

/-- Right neighbor `e_j = [3/8 + 2^{-3j-4}, 3/8 + 2 * 2^{-3j-4}]` of `cePt j` in `𝒟^2`. -/
private def ceRight (j : ℕ) : DiscPoint 2 :=
  { coord := fun _ => (3 * 2 ^ (3 * j + 1) + 1 : ℤ)
    level := -((3 * j + 4 : ℕ) : ℤ) }

/-- Extra point `q_* = [3/8 - 4ε, 3/8 - 3ε]` (`ε = 2^{-3k-6}`) inside the left half of `ceLeft k`,
making `ceLeft k` compressed in `T'` while keeping `3/8 ∈ frontier (T'.geomRegion (ceLeft k))`. -/
private def ceExtra (k : ℕ) : DiscPoint 2 :=
  { coord := fun _ => (3 * 2 ^ (3 * k + 3) - 4 : ℤ)
    level := -((3 * k + 6 : ℕ) : ℤ) }

/-- Right neighbor `[3/8 - 3ε, 3/8 - 2ε]` of `ceExtra k`. -/
private def ceExtraR (k : ℕ) : DiscPoint 2 :=
  { coord := fun _ => (3 * 2 ^ (3 * k + 3) - 3 : ℤ)
    level := -((3 * k + 6 : ℕ) : ℤ) }

/-- Left child `[3/8 - 4ε, 3/8 - 2ε]` of `ceLeft k`. -/
private def ceLeftL (k : ℕ) : DiscPoint 2 :=
  { coord := fun _ => (3 * 2 ^ (3 * k + 2) - 2 : ℤ)
    level := -((3 * k + 5 : ℕ) : ℤ) }

/-- Unit root cell `[0, 1]` at level `0` in `𝒟^2`. -/
def ceRoot : DiscPoint 2 :=
  { coord := fun _ => 0, level := 0 }

private def ceBox24 : DiscPoint 2 := { coord := fun _ => 1, level := -2 }
private def ceBox23 : DiscPoint 2 := { coord := fun _ => 2, level := -3 }
private def ceBox34 : DiscPoint 2 := { coord := fun _ => 3, level := -3 }

private theorem cePt_injective : Function.Injective cePt := by
  intro i j h
  have hl := congrArg DiscPoint.level h
  simp only [cePt] at hl
  omega

private theorem ceRoot_isAncestorOrEq_cePt (j : ℕ) :
    DiscPoint.IsAncestorOrEq ceRoot (cePt j) := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨by simp [ceRoot, cePt]; omega, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]
    simp only [ceRoot, cePt]
    have hto : (0 - -((3 * j + 4 : ℕ) : ℤ)).toNat = 3 * j + 4 := by omega
    rw [hto]
    have hlt : (3 * 2 ^ (3 * j + 1) : ℤ) < (2 ^ (3 * j + 4) : ℤ) := by
      have : (2 ^ (3 * j + 4) : ℤ) = 8 * (2 ^ (3 * j + 1) : ℤ) := by ring
      have hp : (0 : ℤ) < (2 ^ (3 * j + 1) : ℤ) := by positivity
      linarith
    exact Int.ediv_eq_zero_of_lt (by positivity) hlt
  · simp [ceRoot, cePt]; omega

private theorem ceRoot_isAncestorOrEq_ceExtra (k : ℕ) :
    DiscPoint.IsAncestorOrEq ceRoot (ceExtra k) := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨by simp [ceRoot, ceExtra]; omega, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]
    simp only [ceRoot, ceExtra]
    have hto : (0 - -((3 * k + 6 : ℕ) : ℤ)).toNat = 3 * k + 6 := by omega
    rw [hto]
    have hge8 : (8 : ℤ) ≤ (2 ^ (3 * k + 3) : ℤ) := by
      have : (2 ^ (3 * k + 3) : ℤ) = 8 * (2 ^ (3 * k) : ℤ) := by ring
      have h1 : (1 : ℤ) ≤ (2 ^ (3 * k) : ℤ) := by exact_mod_cast Nat.one_le_two_pow (n := 3 * k)
      linarith
    have hlt : (3 * 2 ^ (3 * k + 3) - 4 : ℤ) < (2 ^ (3 * k + 6) : ℤ) := by
      have : (2 ^ (3 * k + 6) : ℤ) = 8 * (2 ^ (3 * k + 3) : ℤ) := by ring
      linarith
    exact Int.ediv_eq_zero_of_lt (by linarith) hlt
  · simp [ceRoot, ceExtra]; omega

private theorem ceRoot_isAncestorOrEq_ceLeft (k : ℕ) :
    DiscPoint.IsAncestorOrEq ceRoot (ceLeft k) := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨by simp [ceRoot, ceLeft]; omega, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]; simp only [ceRoot, ceLeft]
    have hto : (0 - -((3 * k + 4 : ℕ) : ℤ)).toNat = 3 * k + 4 := by omega
    rw [hto]
    have hp : (1 : ℤ) ≤ (2 ^ (3 * k + 1) : ℤ) := by
      exact_mod_cast Nat.one_le_two_pow (n := 3 * k + 1)
    have hlt : (3 * 2 ^ (3 * k + 1) - 1 : ℤ) < (2 ^ (3 * k + 4) : ℤ) := by
      have : (2 ^ (3 * k + 4) : ℤ) = 8 * (2 ^ (3 * k + 1) : ℤ) := by ring
      linarith
    exact Int.ediv_eq_zero_of_lt (by linarith) hlt
  · simp [ceRoot, ceLeft]; omega

private theorem cePt_in_quarter_half (j : ℕ) (r : Fin 1) :
    (1 : ℝ) / 4 ≤ (cePt j).toPoincare.horiz r ∧ (cePt j).toPoincare.horiz r ≤ 1 / 2 := by
  rw [DiscPoint.horiz_toPoincare]
  simp only [cePt]
  have hpow : (2 : ℝ) ^ (-((3 * j + 4 : ℕ) : ℤ)) = ((2 : ℝ) ^ (3 * j + 4))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hpow]
  have h8 : (2 : ℝ) ^ (3 * j + 4) = 8 * (2 : ℝ) ^ (3 * j + 1) := by ring
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * j + 1) := by
    exact_mod_cast Nat.one_le_two_pow (n := 3 * j + 1)
  rw [h8]
  push_cast
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

private theorem ceExtra_in_quarter_half (k : ℕ) (r : Fin 1) :
    (1 : ℝ) / 4 ≤ (ceExtra k).toPoincare.horiz r ∧ (ceExtra k).toPoincare.horiz r ≤ 1 / 2 := by
  rw [DiscPoint.horiz_toPoincare]
  simp only [ceExtra]
  have hpow : (2 : ℝ) ^ (-((3 * k + 6 : ℕ) : ℤ)) = ((2 : ℝ) ^ (3 * k + 6))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
  rw [hpow]
  have h8 : (2 : ℝ) ^ (3 * k + 6) = 8 * (2 : ℝ) ^ (3 * k + 3) := by ring
  have h8ge : (8 : ℝ) ≤ (2 : ℝ) ^ (3 * k + 3) := by
    have : (2 : ℝ) ^ (3 * k + 3) = 8 * (2 : ℝ) ^ (3 * k) := by ring
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (3 * k) := by
      exact_mod_cast Nat.one_le_two_pow (n := 3 * k)
    linarith
  rw [h8]
  push_cast
  constructor
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
  · rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]; linarith

private theorem cePt_isAncestor_cePt {i j : ℕ} (hij : i < j) :
    DiscPoint.IsAncestor (cePt i) (cePt j) := by
  rw [DiscPoint.isAncestor_iff_level_lt]
  refine ⟨by simp [cePt]; omega, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]
    simp only [cePt]
    have hto : (-((3 * i + 4 : ℕ) : ℤ) - -((3 * j + 4 : ℕ) : ℤ)).toNat = 3 * (j - i) := by omega
    rw [hto]
    have hpow : (2 ^ (3 * j + 1) : ℤ) = (2 ^ (3 * i + 1) : ℤ) * (2 ^ (3 * (j - i)) : ℤ) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← mul_assoc, Int.mul_ediv_cancel _ (by positivity)]
  · simp [cePt]; omega

private theorem cePt_leftChild_isAncestor {i j : ℕ} (hij : i < j) :
    DiscPoint.IsAncestorOrEq
      { coord := fun _ => (6 * 2 ^ (3 * i + 1) : ℤ), level := -((3 * i + 5 : ℕ) : ℤ) }
      (cePt j) := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨by simp [cePt]; omega, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]
    simp only [cePt]
    have hto : (-((3 * i + 5 : ℕ) : ℤ) - -((3 * j + 4 : ℕ) : ℤ)).toNat =
        3 * (j - i) - 1 := by omega
    rw [hto]
    have hpow : (3 * 2 ^ (3 * j + 1) : ℤ) =
        (6 * 2 ^ (3 * i + 1) : ℤ) * (2 ^ (3 * (j - i) - 1) : ℤ) := by
      have hexp : (2 ^ (3 * j + 1) : ℤ) =
          2 * (2 ^ (3 * i + 1) : ℤ) * (2 ^ (3 * (j - i) - 1) : ℤ) := by
        have h1 : (2 : ℤ) * 2 ^ (3 * i + 1) * 2 ^ (3 * (j - i) - 1) =
            2 ^ (1 + (3 * i + 1) + (3 * (j - i) - 1)) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        rw [h1]; congr 1; omega
      rw [hexp]; ring
    rw [hpow, Int.mul_ediv_cancel _ (by positivity)]
  · simp [cePt]; omega

private theorem ceBox34_isAncestorOrEq_cePt (j : ℕ) :
    DiscPoint.IsAncestorOrEq ceBox34 (cePt j) := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨by simp [ceBox34, cePt]; omega, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]; simp only [ceBox34, cePt]
    have hto : (-3 - -((3 * j + 4 : ℕ) : ℤ)).toNat = 3 * j + 1 := by omega
    rw [hto, Int.mul_ediv_cancel _ (by positivity)]
  · simp [ceBox34, cePt]; omega

private theorem ceBox23_isAncestorOrEq_ceExtra (k : ℕ) :
    DiscPoint.IsAncestorOrEq ceBox23 (ceExtra k) := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨by simp [ceBox23, ceExtra]; omega, ?_⟩
  ext r
  · rw [DiscPoint.ancestor_coord]; simp only [ceBox23, ceExtra]
    have hto : (-3 - -((3 * k + 6 : ℕ) : ℤ)).toNat = 3 * k + 3 := by omega
    rw [hto]
    have hpow : (0 : ℤ) < (2 ^ (3 * k + 3) : ℤ) := by positivity
    have hge8 : (8 : ℤ) ≤ (2 ^ (3 * k + 3) : ℤ) := by
      have : (2 ^ (3 * k + 3) : ℤ) = 8 * (2 ^ (3 * k) : ℤ) := by ring
      have h1 : (1 : ℤ) ≤ (2 ^ (3 * k) : ℤ) := by exact_mod_cast Nat.one_le_two_pow (n := 3 * k)
      linarith
    have h1 : (2 : ℤ) ≤ (3 * 2 ^ (3 * k + 3) - 4) / (2 ^ (3 * k + 3) : ℤ) :=
      (Int.le_ediv_iff_mul_le hpow).mpr (by linarith)
    have h2 : (3 * 2 ^ (3 * k + 3) - 4) / (2 ^ (3 * k + 3) : ℤ) < 3 :=
      (Int.ediv_lt_iff_lt_mul hpow).mpr (by linarith)
    omega
  · simp [ceBox23, ceExtra]; omega

private theorem ceBox24_parent_box23 : ceBox23.parent = ceBox24 := by
  ext r <;> simp [ceBox23, ceBox24, DiscPoint.parent_coord]

private theorem ceBox24_parent_box34 : ceBox34.parent = ceBox24 := by
  ext r <;> simp [ceBox34, ceBox24, DiscPoint.parent_coord]

private theorem ceRoot_isAncestorOrEq_ceBox24 :
    DiscPoint.IsAncestorOrEq ceRoot ceBox24 := by
  rw [DiscPoint.isAncestorOrEq_iff]
  refine ⟨by simp [ceRoot, ceBox24], ?_⟩
  ext r <;> simp [ceRoot, ceBox24]

private theorem ceExtra_parent_eq (k : ℕ) : (ceExtra k).parent = ceLeftL k := by
  ext r
  · rw [DiscPoint.parent_coord]; simp only [ceExtra, ceLeftL]
    have h2 : (3 * 2 ^ (3 * k + 3) - 4 : ℤ) = 2 * (3 * 2 ^ (3 * k + 2) - 2) := by ring
    rw [h2]; omega
  · simp [ceExtra, ceLeftL]; omega

private theorem ceExtraR_parent_eq (k : ℕ) : (ceExtraR k).parent = ceLeftL k := by
  ext r
  · rw [DiscPoint.parent_coord]; simp only [ceExtraR, ceLeftL]
    have h2 : (3 * 2 ^ (3 * k + 3) - 3 : ℤ) = 2 * (3 * 2 ^ (3 * k + 2) - 2) + 1 := by ring
    rw [h2]; omega
  · simp [ceExtraR, ceLeftL]; omega

private theorem ceLeftL_parent_eq (k : ℕ) : (ceLeftL k).parent = ceLeft k := by
  ext r
  · rw [DiscPoint.parent_coord]; simp only [ceLeftL, ceLeft]
    have h2 : (3 * 2 ^ (3 * k + 2) - 2 : ℤ) = 2 * (3 * 2 ^ (3 * k + 1) - 1) := by ring
    rw [h2]; omega
  · simp [ceLeftL, ceLeft]; omega

private theorem ceLeft_isHorizNeighbor_cePt (k : ℕ) :
    DiscPoint.IsHorizNeighbor (cePt k) (ceLeft k) := by
  rw [DiscPoint.isHorizNeighbor_iff_horizDist_eq_one]
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · rw [DiscPoint.horizDist_le_iff]; intro r; fin_cases r; simp [cePt, ceLeft]
  · have h1 := DiscPoint.le_horizDist (cePt k) (ceLeft k) 0
    have h2 : ((cePt k).coord 0 - (ceLeft k).coord 0).natAbs = 1 := by
      simp [cePt, ceLeft]
    omega

private theorem ceExtra_isHorizNeighbor_ceExtraR (k : ℕ) :
    DiscPoint.IsHorizNeighbor (ceExtra k) (ceExtraR k) := by
  rw [DiscPoint.isHorizNeighbor_iff_horizDist_eq_one]
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · rw [DiscPoint.horizDist_le_iff]; intro r; fin_cases r; simp [ceExtra, ceExtraR]
  · have h1 := DiscPoint.le_horizDist (ceExtra k) (ceExtraR k) 0
    have h2 : ((ceExtra k).coord 0 - (ceExtraR k).coord 0).natAbs = 1 := by
      simp [ceExtra, ceExtraR]
    omega

private theorem cellLCA_eq_of_distinct_children {D : ℕ} {p c₁ c₂ a b : DiscPoint D}
    (hc₁ : c₁.parent = p) (hc₂ : c₂.parent = p) (hne : c₁ ≠ c₂)
    (ha : DiscPoint.IsAncestorOrEq c₁ a) (hb : DiscPoint.IsAncestorOrEq c₂ b) :
    cellLCA a b = some p := by
  have hpa : DiscPoint.IsAncestorOrEq p a := (hc₁ ▸ DiscPoint.isAncestorOrEq_of_parent c₁).trans ha
  have hpb : DiscPoint.IsAncestorOrEq p b := (hc₂ ▸ DiscPoint.isAncestorOrEq_of_parent c₂).trans hb
  obtain ⟨l, hl, hpl⟩ := cellLCA_of_common_ancestor hpa hpb
  have hspec := cellLCA_spec hl
  have hlev_le := (DiscPoint.isAncestorOrEq_iff.mp hpl).1
  rcases eq_or_lt_of_le hlev_le with hlev | hlt
  · have heq : l = p := by
      have h0 : (p.level - l.level).toNat = 0 := by omega
      have := (DiscPoint.isAncestorOrEq_iff.mp hpl).2
      rw [h0, DiscPoint.ancestor_zero] at this
      exact this
    rwa [heq] at hl
  · exfalso
    have hc₁_lev : c₁.level = p.level - 1 := by rw [← hc₁]; simp
    have hc₂_lev : c₂.level = p.level - 1 := by rw [← hc₂]; simp
    have h1 := (DiscPoint.isAncestorOrEq_iff.mp
      (isAncestorOrEq_of_common_desc hspec.1 ha (by omega))).2
    have h2 := (DiscPoint.isAncestorOrEq_iff.mp
      (isAncestorOrEq_of_common_desc hspec.2.1 hb (by omega))).2
    rw [hc₁_lev] at h1
    rw [hc₂_lev] at h2
    exact hne (h1.symm.trans h2)

/-- Helper turning any `Finset (DiscPoint D)` into a strictly Z-order sorted `Array (ZOrderKey D)`
with exact membership equivalence. -/
private noncomputable def sortedKeysOfFinset {D : ℕ} (S : Finset (DiscPoint D)) :
    Array (ZOrderKey D) :=
  (TimeM.mergeSort (S.toList.map ZOrderKey.mk)).ret.toArray

private theorem sortedKeysOfFinset_strict {D : ℕ} (S : Finset (DiscPoint D)) :
    List.Pairwise (· < ·) (sortedKeysOfFinset S).toList := by
  change List.Pairwise (· < ·) (TimeM.mergeSort (S.toList.map ZOrderKey.mk)).ret
  have hnd : (S.toList.map ZOrderKey.mk).Nodup :=
    (List.nodup_map_iff (fun a b h => congrArg ZOrderKey.pt h)).mpr (Finset.nodup_toList S)
  have hle : List.Pairwise (· ≤ ·) (TimeM.mergeSort (S.toList.map ZOrderKey.mk)).ret :=
    TimeM.mergeSort_sorted _
  have hnd' : (TimeM.mergeSort (S.toList.map ZOrderKey.mk)).ret.Nodup :=
    (TimeM.mergeSort_perm _).nodup_iff.mpr hnd
  rw [List.pairwise_iff_getElem] at hle ⊢
  intro i j hi hj hij
  have hne : (TimeM.mergeSort (S.toList.map ZOrderKey.mk)).ret[i] ≠
      (TimeM.mergeSort (S.toList.map ZOrderKey.mk)).ret[j] := by
    intro heq
    have := (List.nodup_iff_injective_getElem.mp hnd') (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq
    simp at this; omega
  exact lt_of_le_of_ne (hle i j hi hj hij) hne

private theorem sortedKeysOfFinset_mem {D : ℕ} (S : Finset (DiscPoint D)) (x : ZOrderKey D) :
    x ∈ (sortedKeysOfFinset S).toList ↔ x.pt ∈ S := by
  change x ∈ (TimeM.mergeSort (S.toList.map ZOrderKey.mk)).ret ↔ x.pt ∈ S
  rw [(TimeM.mergeSort_perm _).mem_iff, List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩; exact Finset.mem_toList.mp hp
  · intro hx; exact ⟨x.pt, Finset.mem_toList.mpr hx, by cases x; rfl⟩

/-- Point `3/8` in `ℝ^1` (`EuclideanSpace ℝ (Fin 1)`). -/
private noncomputable def ptThreeEighths : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ => (3 : ℝ) / 8

private theorem three_eighths_eq (j : ℕ) :
    ((3 * 2 ^ (3 * j + 1) : ℤ) : ℝ) * (2 : ℝ) ^ (-((3 * j + 4 : ℕ) : ℤ)) = 3 / 8 := by
  rw [zpow_neg, zpow_natCast]
  have h8 : (2 : ℝ) ^ (3 * j + 4) = 8 * (2 : ℝ) ^ (3 * j + 1) := by ring
  push_cast; rw [h8]; field_simp

private theorem regionsAdjacent_cePt_ceLeft (j k : ℕ) :
    RegionsAdjacent (cePt j).cellProj (ceLeft k).cellProj := by
  rw [regionsAdjacent_iff]
  have hv1 := three_eighths_eq j
  have hv2 := three_eighths_eq k
  push_cast at hv1 hv2
  refine ⟨⟨ptThreeEighths, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [(cePt j).closure_cellProj_eq, DiscPoint.mem_cellProj_iff]
      intro r; fin_cases r; simp only [cePt, ptThreeEighths, PiLp.toLp_apply]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(3 * (j : ℤ) + 4)) := by positivity
      push_cast; constructor <;> linarith
    · rw [(cePt j).interior_cellProj_eq, DiscPoint.mem_cellProjOpen_iff]
      intro h; have h0 := (h 0).1; simp only [cePt, ptThreeEighths, PiLp.toLp_apply] at h0
      push_cast at h0; linarith
  · refine ⟨?_, ?_⟩
    · rw [(ceLeft k).closure_cellProj_eq, DiscPoint.mem_cellProj_iff]
      intro r; fin_cases r; simp only [ceLeft, ptThreeEighths, PiLp.toLp_apply]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(3 * (k : ℤ) + 4)) := by positivity
      push_cast; constructor <;> linarith
    · rw [(ceLeft k).interior_cellProj_eq, DiscPoint.mem_cellProjOpen_iff]
      intro h; have h0 := (h 0).2; simp only [ceLeft, ptThreeEighths, PiLp.toLp_apply] at h0
      push_cast at h0; linarith
  · rw [(cePt j).interior_cellProj_eq, (ceLeft k).interior_cellProj_eq, Set.disjoint_left]
    intro x h1 h2
    have hx1 := (DiscPoint.mem_cellProjOpen_iff.mp h1) 0
    have hx2 := (DiscPoint.mem_cellProjOpen_iff.mp h2) 0
    simp only [cePt] at hx1; simp only [ceLeft] at hx2
    push_cast at hx1 hx2; linarith

private theorem regionsAdjacent_cePt_ceLeft_diff_ceLeftL (j k : ℕ) :
    RegionsAdjacent (cePt j).cellProj ((ceLeft k).cellProj \ (ceLeftL k).cellProj) := by
  rw [regionsAdjacent_iff]
  have hv1 := three_eighths_eq j
  have hv2 := three_eighths_eq k
  push_cast at hv1 hv2
  have hbase := regionsAdjacent_iff.mp (regionsAdjacent_cePt_ceLeft j k)
  refine ⟨⟨ptThreeEighths, ?_, ?_⟩, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [(cePt j).closure_cellProj_eq, DiscPoint.mem_cellProj_iff]
      intro r; fin_cases r; simp only [cePt, ptThreeEighths, PiLp.toLp_apply]
      have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(3 * (j : ℤ) + 4)) := by positivity
      push_cast; constructor <;> linarith
    · rw [(cePt j).interior_cellProj_eq, DiscPoint.mem_cellProjOpen_iff]
      intro h; have h0 := (h 0).1; simp only [cePt, ptThreeEighths, PiLp.toLp_apply] at h0
      push_cast at h0; linarith
  · refine ⟨?_, ?_⟩
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) ((2 : ℝ) ^ (-((3 * k + 6 : ℕ) : ℤ)))
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by positivity)
      let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (3 : ℝ) / 8 - δ
      refine ⟨y, ⟨?_, ?_⟩, ?_⟩
      · rw [DiscPoint.mem_cellProj_iff]
        intro r; fin_cases r; simp only [ceLeft, y]
        have hδ_le : δ ≤ (2 : ℝ) ^ (-((3 * k + 6 : ℕ) : ℤ)) := min_le_right _ _
        have hpow_le : (2 : ℝ) ^ (-((3 * k + 6 : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((3 * k + 4 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ one_le_two (by omega)
        push_cast at hδ_le hpow_le ⊢
        constructor <;> linarith
      · rw [DiscPoint.mem_cellProj_iff]; intro hy
        have h0 := (hy 0).2
        simp only [ceLeftL, y] at h0
        have hvalL : (((3 * 2 ^ (3 * k + 2) - 2 : ℤ) : ℝ) + 1) *
            (2 : ℝ) ^ (-((3 * k + 5 : ℕ) : ℤ)) =
            3 / 8 - (2 : ℝ) ^ (-((3 * k + 5 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_natCast]
          have h1 : (2 : ℝ) ^ (3 * k + 5) = 8 * (2 : ℝ) ^ (3 * k + 2) := by ring
          push_cast; rw [h1]; field_simp; ring
        have hδ_le : δ ≤ (2 : ℝ) ^ (-((3 * k + 6 : ℕ) : ℤ)) := min_le_right _ _
        have h2eq : (2 : ℝ) ^ (-((3 * k + 5 : ℕ) : ℤ)) =
            2 * (2 : ℝ) ^ (-((3 * k + 6 : ℕ) : ℤ)) := by
          have : (-((3 * k + 5 : ℕ) : ℤ)) = (-((3 * k + 6 : ℕ) : ℤ)) + 1 := by omega
          rw [this, zpow_add_one₀ two_ne_zero]; ring
        have hp : (0 : ℝ) < (2 : ℝ) ^ (-((3 * k + 6 : ℕ) : ℤ)) := by positivity
        push_cast at h0 hvalL hδ_le h2eq hp
        linarith
      · rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have hsum : ∑ r : Fin 1, ‖(ptThreeEighths - y) r‖ ^ 2 = δ ^ 2 := by
          simp [ptThreeEighths, y, Real.norm_of_nonneg hδ_pos.le]
        rw [hsum, Real.sqrt_sq hδ_pos.le]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · intro hint
      have hmem : ptThreeEighths ∈ interior (ceLeft k).cellProj :=
        interior_mono Set.sdiff_subset hint
      rw [(ceLeft k).interior_cellProj_eq, DiscPoint.mem_cellProjOpen_iff] at hmem
      have h0 := (hmem 0).2
      simp only [ceLeft, ptThreeEighths, PiLp.toLp_apply] at h0
      push_cast at h0; linarith
  · exact hbase.2.mono_right (interior_mono Set.sdiff_subset)

/-! ### Verified Case-1 Counterexample to Literal Lemma `lem:adj1` (`main.tex:1091-1095`) -/

/-- **Verified Case-1 disproof of literal Lemma `lem:adj1` (`main.tex:1091-1095`)**:
For every `k : ℕ`, there exist a finite nonempty `P ⊂ 𝒟^2` satisfying the Section 8 standing
assumption `x(P) ⊂ [1/4, 1/2]`, its exact minimal compressed quadtree `T`, its exact paper
refinement `T'` (`main.tex:1071-1078`), and a leaf cell `ν'` of `T'` such that at least `k`
distinct compressed nodes `ν` of `T` have outer boxes `ν.cellProj` (`𝒞_x(ν)`) adjacent to
`ν'.cellProj`. -/
theorem lem_adj1_literal_counterexample (k : ℕ) :
    ∃ (P : Finset (DiscPoint 2)) (T T' : CompressedQuadtree 2) (ν' : DiscPoint 2)
      (A : Finset (DiscPoint 2)),
      P.Nonempty ∧
      (∀ p ∈ P, ∀ r : Fin 1, (1 : ℝ) / 4 ≤ p.toPoincare.horiz r ∧ p.toPoincare.horiz r ≤ 1 / 2) ∧
      T.root = ceRoot ∧ T.points = P ∧
      T'.root = ceRoot ∧
      T'.points = P ∪
        ((T.nodes.filter fun u => ∃ p ∈ T.points, DiscPoint.IsAncestorOrEq u p).biUnion
          DiscPoint.horizNeighborFinset).filter (fun w => DiscPoint.IsAncestorOrEq ceRoot w) ∧
      IsRefinementOf T' T ∧
      T'.IsLeaf ν' ∧
      A ⊆ T.nodes ∧ k ≤ A.card ∧
      ∀ ν ∈ A, T.IsCompressed ν ∧ RegionsAdjacent ν.cellProj ν'.cellProj := by
  let P : Finset (DiscPoint 2) := (Finset.range (k + 1)).image cePt
  let S : Finset (DiscPoint 2) := insert ceRoot P
  have hP_ne : P.Nonempty := ⟨cePt 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  have hP_sub : ∀ p ∈ P, DiscPoint.IsAncestorOrEq ceRoot p := by
    intro p hp; rw [Finset.mem_image] at hp; obtain ⟨j, -, rfl⟩ := hp
    exact ceRoot_isAncestorOrEq_cePt j
  have hS_sub : ∀ ν ∈ S, DiscPoint.IsAncestorOrEq ceRoot ν := by
    intro ν hν; rcases Finset.mem_insert.mp hν with rfl | hp
    · exact DiscPoint.isAncestorOrEq_of_ancestor _ 0
    · exact hP_sub ν hp
  have hS_chain : ∀ a ∈ S, ∀ b ∈ S,
      DiscPoint.IsAncestorOrEq a b ∨ DiscPoint.IsAncestorOrEq b a := by
    intro a ha b hb
    rcases Finset.mem_insert.mp ha with rfl | haP
    · exact Or.inl (hS_sub b hb)
    · rcases Finset.mem_insert.mp hb with rfl | hbP
      · exact Or.inr (hP_sub a haP)
      · rw [Finset.mem_image] at haP hbP
        obtain ⟨i, -, rfl⟩ := haP; obtain ⟨j, -, rfl⟩ := hbP
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact Or.inl (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
            (Or.inr (cePt_isAncestor_cePt hlt)))
        · exact Or.inl (DiscPoint.isAncestorOrEq_of_ancestor _ 0)
        · exact Or.inr (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
            (Or.inr (cePt_isAncestor_cePt hgt)))
  have hS_no_ord : ∀ ν ∈ S,
      ¬ 2 ≤ (ν.childrenFinset.filter fun ch =>
        ∃ x ∈ S, DiscPoint.IsAncestorOrEq ch x).card := by
    intro ν hν h2
    have hgt1 : 1 < (ν.childrenFinset.filter fun ch =>
        ∃ x ∈ S, DiscPoint.IsAncestorOrEq ch x).card := by omega
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp hgt1
    rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff] at hc₁ hc₂
    obtain ⟨hp₁, x₁, hx₁, hanc₁⟩ := hc₁
    obtain ⟨hp₂, x₂, hx₂, hanc₂⟩ := hc₂
    have hc₁_lev : c₁.level = ν.level - 1 := by rw [← hp₁]; simp
    have hc₂_lev : c₂.level = ν.level - 1 := by rw [← hp₂]; simp
    rcases hS_chain x₁ hx₁ x₂ hx₂ with h12 | h21
    · have hc₁₂ := hanc₁.trans h12
      have h1 := (DiscPoint.isAncestorOrEq_iff.mp hc₁₂).2
      have h2 := (DiscPoint.isAncestorOrEq_iff.mp hanc₂).2
      rw [hc₁_lev] at h1; rw [hc₂_lev] at h2
      exact hne (h1.symm.trans h2)
    · have hc₂₁ := hanc₂.trans h21
      have h1 := (DiscPoint.isAncestorOrEq_iff.mp hanc₁).2
      have h2 := (DiscPoint.isAncestorOrEq_iff.mp hc₂₁).2
      rw [hc₁_lev] at h1; rw [hc₂_lev] at h2
      exact hne (h1.symm.trans h2)
  let T : CompressedQuadtree 2 :=
    { root := ceRoot
      points := P
      points_sub := hP_sub
      skeleton := S
      nodes := S
      root_mem_skeleton := Finset.mem_insert_self ..
      points_subset_skeleton := Finset.subset_insert ..
      skeleton_sub := hS_sub
      skeleton_lca_closed := fun a ha b hb c hlca => by
        rcases hS_chain a ha b hb with hab | hba
        · have h1 := cellLCA_of_isAncestorOrEq hab
          rw [hlca] at h1; exact Option.some.inj h1 ▸ ha
        · have h1 := cellLCA_of_isAncestorOrEq hba
          rw [cellLCA_comm, hlca] at h1; exact Option.some.inj h1 ▸ hb
      skeleton_nonempty_of_ne_root := fun ν hν hne =>
        ⟨ν, (Finset.mem_insert.mp hν).resolve_left hne, DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩
      skeleton_card_le := by
        have h1 := Finset.card_insert_le ceRoot P
        dsimp only [S]; omega
      nodes_eq := by
        have hemp : S.filter (fun ν => 2 ≤ (ν.childrenFinset.filter fun ch =>
            ∃ x ∈ S, DiscPoint.IsAncestorOrEq ch x).card) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun ν hν => hS_no_ord ν hν
        rw [hemp, Finset.biUnion_empty, Finset.union_empty]
      sortedNodes := sortedKeysOfFinset S
      sortedNodes_strict := sortedKeysOfFinset_strict S
      sortedNodes_mem := sortedKeysOfFinset_mem S
      sortedPoints := sortedKeysOfFinset P
      sortedPoints_strict := sortedKeysOfFinset_strict P
      sortedPoints_mem := sortedKeysOfFinset_mem P }
  let P' : Finset (DiscPoint 2) := P ∪
    ((T.nodes.filter fun u => ∃ p ∈ T.points, DiscPoint.IsAncestorOrEq u p).biUnion
      DiscPoint.horizNeighborFinset).filter (fun w => DiscPoint.IsAncestorOrEq ceRoot w)
  have hP'_sub : ∀ p ∈ P'.toList, DiscPoint.IsAncestorOrEq ceRoot p := by
    intro p hp
    rw [Finset.mem_toList, Finset.mem_union] at hp
    rcases hp with h1 | h2
    · exact hP_sub p h1
    · exact (Finset.mem_filter.mp h2).2
  let T' : CompressedQuadtree 2 := (buildCompressedQuadtreeM ceRoot P'.toList hP'_sub).ret
  have hT'_root : T'.root = ceRoot := buildCompressedQuadtreeM_root ceRoot P'.toList hP'_sub
  have hT'_pts : T'.points = P' := by
    rw [buildCompressedQuadtreeM_points, Finset.toList_toFinset]
  have hP_minLev : ∀ p ∈ P, -((3 * k + 4 : ℕ) : ℤ) ≤ p.level := by
    intro p hp; rw [Finset.mem_image] at hp; obtain ⟨j, hj, rfl⟩ := hp
    rw [Finset.mem_range] at hj; simp [cePt]; omega
  have hP'_minLev : ∀ w ∈ P', -((3 * k + 4 : ℕ) : ℤ) ≤ w.level := by
    intro w hw; rw [Finset.mem_union] at hw
    rcases hw with h1 | h2
    · exact hP_minLev w h1
    · rw [Finset.mem_filter, Finset.mem_biUnion] at h2
      obtain ⟨⟨u, hu, hnbr⟩, _⟩ := h2
      rw [Finset.mem_filter] at hu
      obtain ⟨p, hp, hup⟩ := hu.2
      have h1 := hP_minLev p hp
      have h2 := (DiscPoint.isAncestorOrEq_iff.mp hup).1
      have h3 := (DiscPoint.mem_horizNeighborFinset_iff.mp hnbr).1
      omega
  have hwk_in_P' : ceLeft k ∈ P' := by
    rw [Finset.mem_union]; right
    rw [Finset.mem_filter]
    refine ⟨?_, ceRoot_isAncestorOrEq_ceLeft k⟩
    rw [Finset.mem_biUnion]
    have hpk : cePt k ∈ P := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    exact ⟨cePt k, Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hpk,
      ⟨cePt k, hpk, DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩⟩,
      DiscPoint.mem_horizNeighborFinset_iff.mpr (ceLeft_isHorizNeighbor_cePt k)⟩
  have hwk_leaf : T'.IsLeaf (ceLeft k) := by
    have hmem : ceLeft k ∈ T'.nodes := T'.points_subset_nodes (hT'_pts ▸ hwk_in_P')
    rw [T'.isLeaf_iff, T'.nonEmptyChildCount_eq_points hmem]
    refine ⟨hmem, Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun ch hch => ?_)⟩
    rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff] at hch
    obtain ⟨hpar, w, hw, hchw⟩ := hch
    rw [hT'_pts] at hw
    have h1 := hP'_minLev w hw
    have h2 := (DiscPoint.isAncestorOrEq_iff.mp hchw).1
    have h3 : ch.level = (ceLeft k).level - 1 := by rw [← hpar]; simp
    simp only [ceLeft] at h3; omega
  have href : IsRefinementOf T' T := by
    rw [isRefinementOf_iff]
    refine ⟨fun u hu _ => ?_, fun u hu hne w hw hroot => ?_⟩
    · rcases Finset.mem_insert.mp hu with rfl | huP
      · exact hT'_root ▸ T'.root_mem_nodes
      · exact T'.points_subset_nodes (hT'_pts ▸ Finset.mem_union_left _ huP)
    · apply T'.points_subset_nodes
      rw [hT'_pts, Finset.mem_union]; right
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hne⟩, hw⟩, hT'_root ▸ hroot⟩
  have hce_comp : ∀ j < k, T.IsCompressed (cePt j) := by
    intro j hj
    have hpj : cePt j ∈ P := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
    have hmem : cePt j ∈ T.nodes := Finset.mem_insert_of_mem hpj
    rw [T.isCompressed_iff, T.nonEmptyChildCount_eq_points hmem]
    refine ⟨hmem, ?_⟩
    let chL : DiscPoint 2 :=
      { coord := fun _ => (6 * 2 ^ (3 * j + 1) : ℤ), level := -((3 * j + 5 : ℕ) : ℤ) }
    have hchL_par : chL.parent = cePt j := by
      ext r
      · rw [DiscPoint.parent_coord]; simp only [chL, cePt]
        have : (6 * 2 ^ (3 * j + 1) : ℤ) = 2 * (3 * 2 ^ (3 * j + 1) : ℤ) := by ring
        rw [this]; omega
      · simp [chL, cePt]; omega
    have hfilt_eq :
        ((cePt j).childrenFinset.filter fun ch =>
          ∃ p ∈ T.points, DiscPoint.IsAncestorOrEq ch p) = {chL} := by
      ext ch
      simp only [Finset.mem_filter, Finset.mem_singleton, DiscPoint.mem_childrenFinset_iff,
        DiscPoint.isChild_iff]
      constructor
      · rintro ⟨hpar, p, hp, hchp⟩
        rw [Finset.mem_image] at hp; obtain ⟨m, -, rfl⟩ := hp
        have hch_lev : ch.level = -((3 * j + 5 : ℕ) : ℤ) := by
          have hl := congrArg DiscPoint.level hpar
          simp only [DiscPoint.parent_level, cePt] at hl; omega
        have hlt_jm : j < m := by
          have := (DiscPoint.isAncestorOrEq_iff.mp hchp).1
          simp only [cePt] at this; omega
        have h1 := (DiscPoint.isAncestorOrEq_iff.mp hchp).2
        have h2 := (DiscPoint.isAncestorOrEq_iff.mp (cePt_leftChild_isAncestor hlt_jm)).2
        rw [hch_lev] at h1
        exact h1.symm.trans h2
      · rintro rfl
        exact ⟨hchL_par, cePt (j + 1),
          Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)),
          cePt_leftChild_isAncestor (Nat.lt_succ_self j)⟩
    rw [hfilt_eq, Finset.card_singleton]
  refine ⟨P, T, T', ceLeft k, (Finset.range k).image cePt,
    hP_ne, ?_, rfl, rfl, hT'_root, hT'_pts, href, hwk_leaf, ?_, ?_, ?_⟩
  · intro p hp r; rw [Finset.mem_image] at hp; obtain ⟨j, -, rfl⟩ := hp
    exact cePt_in_quarter_half j r
  · intro ν hν; rw [Finset.mem_image] at hν; obtain ⟨j, hj, rfl⟩ := hν
    exact ((T.isCompressed_iff _).mp (hce_comp j (Finset.mem_range.mp hj))).1
  · rw [Finset.card_image_of_injective _ cePt_injective, Finset.card_range]
  · intro ν hν; rw [Finset.mem_image] at hν; obtain ⟨j, hj, rfl⟩ := hν
    exact ⟨hce_comp j (Finset.mem_range.mp hj), regionsAdjacent_cePt_ceLeft j k⟩

/-! ### Verified Case-1 Counterexample to Literal Lemma `lem:adj2` (`main.tex:1118-1122`) -/

private theorem ceBox23_ne_ceBox34 : ceBox23 ≠ ceBox34 := by
  intro h; have := congrArg (fun p => p.coord 0) h; simp [ceBox23, ceBox34] at this

private theorem ceLeft_isAncestorOrEq_ceExtra (k : ℕ) :
    DiscPoint.IsAncestorOrEq (ceLeft k) (ceExtra k) :=
  (ceLeftL_parent_eq k ▸ DiscPoint.isAncestorOrEq_of_parent _).trans
    (ceExtra_parent_eq k ▸ DiscPoint.isAncestorOrEq_of_parent _)

private theorem ceLeft_isAncestorOrEq_ceExtraR (k : ℕ) :
    DiscPoint.IsAncestorOrEq (ceLeft k) (ceExtraR k) :=
  (ceLeftL_parent_eq k ▸ DiscPoint.isAncestorOrEq_of_parent _).trans
    (ceExtraR_parent_eq k ▸ DiscPoint.isAncestorOrEq_of_parent _)

/-- No point with `coord 0 < 3 * 2^{m}` at level `-(m + 3)` can lie under `cePt j`. -/
private theorem not_cePt_isAncestorOrEq_of_coord_lt {j : ℕ} {w : DiscPoint 2}
    (_hlev : w.level ≤ (cePt j).level)
    (hlt : w.coord 0 < (3 * 2 ^ (3 * j + 1) : ℤ) * (2 ^ ((cePt j).level - w.level).toNat : ℤ)) :
    ¬ DiscPoint.IsAncestorOrEq (cePt j) w := by
  intro h
  have hc := congrArg (fun p => p.coord 0) (DiscPoint.isAncestorOrEq_iff.mp h).2
  rw [DiscPoint.ancestor_coord] at hc
  have hpow : (0 : ℤ) < (2 ^ ((cePt j).level - w.level).toNat : ℤ) := by positivity
  have hlt' : w.coord 0 / (2 ^ ((cePt j).level - w.level).toNat : ℤ) <
      (3 * 2 ^ (3 * j + 1) : ℤ) := (Int.ediv_lt_iff_lt_mul hpow).mpr hlt
  have hce : w.coord 0 / (2 ^ ((cePt j).level - w.level).toNat : ℤ) =
      (3 * 2 ^ (3 * j + 1) : ℤ) := hc
  omega

private def ceAdj2P (k : ℕ) : Finset (DiscPoint 2) :=
  insert (ceExtra k) ((Finset.range (k + 1)).image cePt)

private def ceAdj2N (k : ℕ) : Finset (DiscPoint 2) :=
  insert ceBox23 (insert ceBox34 (insert ceRoot (insert ceBox24 (ceAdj2P k))))

private def ceAdj2P' (k : ℕ) : Finset (DiscPoint 2) :=
  ceAdj2P k ∪
    (((ceAdj2N k).filter fun u => ∃ p ∈ ceAdj2P k, DiscPoint.IsAncestorOrEq u p).biUnion
      DiscPoint.horizNeighborFinset).filter (fun w => DiscPoint.IsAncestorOrEq ceRoot w)

private theorem ceAdj2_build_base (k : ℕ) :
    ∃ T : CompressedQuadtree 2,
      T.root = ceRoot ∧ T.points = ceAdj2P k ∧ T.nodes = ceAdj2N k := by
  let P0 : Finset (DiscPoint 2) := (Finset.range (k + 1)).image cePt
  let P : Finset (DiscPoint 2) := insert (ceExtra k) P0
  let S : Finset (DiscPoint 2) := insert ceRoot (insert ceBox24 P)
  let N : Finset (DiscPoint 2) := insert ceBox23 (insert ceBox34 S)
  have hP_sub : ∀ p ∈ P, DiscPoint.IsAncestorOrEq ceRoot p := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp0
    · exact ceRoot_isAncestorOrEq_ceExtra k
    · rw [Finset.mem_image] at hp0; obtain ⟨j, -, rfl⟩ := hp0
      exact ceRoot_isAncestorOrEq_cePt j
  have hS_sub : ∀ ν ∈ S, DiscPoint.IsAncestorOrEq ceRoot ν := by
    intro ν hν
    rcases Finset.mem_insert.mp hν with rfl | hν1
    · exact DiscPoint.isAncestorOrEq_of_ancestor _ 0
    · rcases Finset.mem_insert.mp hν1 with rfl | hνP
      · exact ceRoot_isAncestorOrEq_ceBox24
      · exact hP_sub ν hνP
  have hBox24_P : ∀ p ∈ P, DiscPoint.IsAncestorOrEq ceBox24 p := by
    intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp0
    · exact (ceBox24_parent_box23 ▸ DiscPoint.isAncestorOrEq_of_parent ceBox23).trans
        (ceBox23_isAncestorOrEq_ceExtra k)
    · rw [Finset.mem_image] at hp0; obtain ⟨j, -, rfl⟩ := hp0
      exact (ceBox24_parent_box34 ▸ DiscPoint.isAncestorOrEq_of_parent ceBox34).trans
        (ceBox34_isAncestorOrEq_cePt j)
  have hS_lca : ∀ a ∈ S, ∀ b ∈ S, ∀ c, cellLCA a b = some c → c ∈ S := by
    intro a ha b hb c hlca
    have hcomp : ∀ u v, DiscPoint.IsAncestorOrEq u v → u ∈ S → cellLCA u v = some c → c ∈ S := by
      intro u v huv hu h; rw [cellLCA_of_isAncestorOrEq huv] at h
      exact Option.some.inj h ▸ hu
    have hcomp' : ∀ u v, DiscPoint.IsAncestorOrEq v u → v ∈ S → cellLCA u v = some c → c ∈ S := by
      intro u v hvu hv h; rw [cellLCA_comm, cellLCA_of_isAncestorOrEq hvu] at h
      exact Option.some.inj h ▸ hv
    rcases Finset.mem_insert.mp ha with rfl | ha1
    · exact hcomp ceRoot b (hS_sub b hb) ha hlca
    · rcases Finset.mem_insert.mp hb with rfl | hb1
      · exact hcomp' a ceRoot (hS_sub a ha) hb hlca
      · rcases Finset.mem_insert.mp ha1 with rfl | haP
        · rcases Finset.mem_insert.mp hb1 with rfl | hbP
          · exact hcomp ceBox24 ceBox24 (DiscPoint.isAncestorOrEq_of_ancestor _ 0) ha hlca
          · exact hcomp ceBox24 b (hBox24_P b hbP) ha hlca
        · rcases Finset.mem_insert.mp hb1 with rfl | hbP
          · exact hcomp' a ceBox24 (hBox24_P a haP) hb hlca
          · rcases Finset.mem_insert.mp haP with rfl | ha0
            · rcases Finset.mem_insert.mp hbP with rfl | hb0
              · exact hcomp _ _ (DiscPoint.isAncestorOrEq_of_ancestor _ 0) ha hlca
              · rw [Finset.mem_image] at hb0; obtain ⟨j, -, rfl⟩ := hb0
                have h := cellLCA_eq_of_distinct_children ceBox24_parent_box23 ceBox24_parent_box34
                  ceBox23_ne_ceBox34 (ceBox23_isAncestorOrEq_ceExtra k)
                  (ceBox34_isAncestorOrEq_cePt j)
                rw [hlca] at h
                exact Option.some.inj h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
            · rcases Finset.mem_insert.mp hbP with rfl | hb0
              · rw [Finset.mem_image] at ha0; obtain ⟨j, -, rfl⟩ := ha0
                have h := cellLCA_eq_of_distinct_children ceBox24_parent_box34 ceBox24_parent_box23
                  ceBox23_ne_ceBox34.symm (ceBox34_isAncestorOrEq_cePt j)
                  (ceBox23_isAncestorOrEq_ceExtra k)
                rw [hlca] at h
                exact Option.some.inj h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
              · rw [Finset.mem_image] at ha0 hb0
                obtain ⟨i, -, rfl⟩ := ha0; obtain ⟨j, -, rfl⟩ := hb0
                rcases lt_trichotomy i j with hlt | rfl | hgt
                · exact hcomp _ _ (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
                    (Or.inr (cePt_isAncestor_cePt hlt))) ha hlca
                · exact hcomp _ _ (DiscPoint.isAncestorOrEq_of_ancestor _ 0) ha hlca
                · exact hcomp' _ _ (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr
                    (Or.inr (cePt_isAncestor_cePt hgt))) hb hlca
  have hS_ord : S.filter (fun ν => 2 ≤ (ν.childrenFinset.filter fun ch =>
      ∃ x ∈ S, DiscPoint.IsAncestorOrEq ch x).card) = {ceBox24} := by
    ext ν
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hνS, h2⟩
      by_contra hne
      have hgt1 : 1 < (ν.childrenFinset.filter fun ch =>
          ∃ x ∈ S, DiscPoint.IsAncestorOrEq ch x).card := by omega
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp hgt1
      rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff] at hc₁ hc₂
      obtain ⟨hp₁, x₁, hx₁, hanc₁⟩ := hc₁
      obtain ⟨hp₂, x₂, hx₂, hanc₂⟩ := hc₂
      have hc₁_lev : c₁.level = ν.level - 1 := by rw [← hp₁]; simp
      have hc₂_lev : c₂.level = ν.level - 1 := by rw [← hp₂]; simp
      have hroot_not : ∀ x ∈ S, x ≠ ceRoot → DiscPoint.IsAncestorOrEq ceBox24 x := by
        intro x hx hxne
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact absurd rfl hxne
        · rcases Finset.mem_insert.mp hx1 with rfl | hxP
          · exact DiscPoint.isAncestorOrEq_of_ancestor _ 0
          · exact hBox24_P x hxP
      rcases Finset.mem_insert.mp hνS with rfl | hν1
      · -- `ν = ceRoot`: all strict descendants in `S` lie below `ceBox24`, hence in the same child!
        have hx₁_ne : x₁ ≠ ceRoot := fun h => by
          have := (DiscPoint.isAncestorOrEq_iff.mp hanc₁).1; rw [h] at this; omega
        have hx₂_ne : x₂ ≠ ceRoot := fun h => by
          have := (DiscPoint.isAncestorOrEq_iff.mp hanc₂).1; rw [h] at this; omega
        have h1 := isAncestorOrEq_of_common_desc (hroot_not x₁ hx₁ hx₁_ne) hanc₁ (by
          simp [ceBox24, ceRoot] at hc₁_lev ⊢; omega)
        have h2 := isAncestorOrEq_of_common_desc (hroot_not x₂ hx₂ hx₂_ne) hanc₂ (by
          simp [ceBox24, ceRoot] at hc₂_lev ⊢; omega)
        have he1 := (DiscPoint.isAncestorOrEq_iff.mp h1).2
        have he2 := (DiscPoint.isAncestorOrEq_iff.mp h2).2
        rw [hc₁_lev] at he1; rw [hc₂_lev] at he2
        exact hcne (he1.symm.trans he2)
      · rcases Finset.mem_insert.mp hν1 with rfl | hνP
        · exact hne rfl
        · -- `ν ∈ P`: `ceExtra k` has min level, and `cePt j` only has `cePt m` (`m > j`) below.
          have hdesc_P : ∀ x ∈ S, DiscPoint.IsAncestor ν x → x ∈ P := by
            intro x hx hanc
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · exfalso; have h1 := hanc.level_lt
              have h2 := (DiscPoint.isAncestorOrEq_iff.mp (hP_sub ν hνP)).1; omega
            · rcases Finset.mem_insert.mp hx1 with rfl | hxP
              · exfalso; have h1 := hanc.level_lt
                have h2 := (DiscPoint.isAncestorOrEq_iff.mp (hBox24_P ν hνP)).1; omega
              · exact hxP
          have hx₁_anc : DiscPoint.IsAncestor ν x₁ :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
              ((hp₁ ▸ DiscPoint.isAncestorOrEq_of_parent c₁).trans hanc₁)).resolve_left
              (fun h => by
                have := (DiscPoint.isAncestorOrEq_iff.mp hanc₁).1; rw [← h] at this; omega)
          have hx₂_anc : DiscPoint.IsAncestor ν x₂ :=
            (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
              ((hp₂ ▸ DiscPoint.isAncestorOrEq_of_parent c₂).trans hanc₂)).resolve_left
              (fun h => by
                have := (DiscPoint.isAncestorOrEq_iff.mp hanc₂).1; rw [← h] at this; omega)
          have hx₁P := hdesc_P x₁ hx₁ hx₁_anc
          have hx₂P := hdesc_P x₂ hx₂ hx₂_anc
          rcases Finset.mem_insert.mp hνP with rfl | hν0
          · -- `ν = ceExtra k`: no point in `P` has level `< -(3k + 6)`.
            have hlt := hx₁_anc.level_lt
            rcases Finset.mem_insert.mp hx₁P with rfl | hx₁0
            · omega
            · rw [Finset.mem_image] at hx₁0; obtain ⟨m, hm, rfl⟩ := hx₁0
              rw [Finset.mem_range] at hm; simp only [ceExtra, cePt] at hlt; omega
          · rw [Finset.mem_image] at hν0; obtain ⟨j, -, rfl⟩ := hν0
            -- Neither `x₁` nor `x₂` can be `ceExtra k` (disjoint under `ceBox23` vs `ceBox34`).
            have hnot_ex : ∀ x ∈ P, DiscPoint.IsAncestor (cePt j) x → x ∈ P0 := by
              intro x hx hanc
              rcases Finset.mem_insert.mp hx with rfl | hx0
              · exfalso
                have h34 := (ceBox34_isAncestorOrEq_cePt j).trans
                  (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hanc))
                have h23 := ceBox23_isAncestorOrEq_ceExtra k
                have h1 := (DiscPoint.isAncestorOrEq_iff.mp h34).2
                have h2 := (DiscPoint.isAncestorOrEq_iff.mp h23).2
                simp only [ceBox23, ceBox34] at h1 h2
                exact ceBox23_ne_ceBox34 (h2.symm.trans h1)
              · exact hx0
            have h10 := hnot_ex x₁ hx₁P hx₁_anc
            have h20 := hnot_ex x₂ hx₂P hx₂_anc
            rw [Finset.mem_image] at h10 h20
            obtain ⟨m₁, -, rfl⟩ := h10; obtain ⟨m₂, -, rfl⟩ := h20
            have hm₁ : j < m₁ := by
              have := hx₁_anc.level_lt; simp only [cePt] at this; omega
            have hm₂ : j < m₂ := by
              have := hx₂_anc.level_lt; simp only [cePt] at this; omega
            have he1 := (DiscPoint.isAncestorOrEq_iff.mp hanc₁).2
            have he2 := (DiscPoint.isAncestorOrEq_iff.mp hanc₂).2
            have hl1 := (DiscPoint.isAncestorOrEq_iff.mp (cePt_leftChild_isAncestor hm₁)).2
            have hl2 := (DiscPoint.isAncestorOrEq_iff.mp (cePt_leftChild_isAncestor hm₂)).2
            have hlev_eq : c₁.level = -((3 * j + 5 : ℕ) : ℤ) := by
              simp only [cePt] at hc₁_lev; omega
            have hlev_eq2 : c₂.level = -((3 * j + 5 : ℕ) : ℤ) := by
              simp only [cePt] at hc₂_lev; omega
            rw [hlev_eq] at he1; rw [hlev_eq2] at he2
            exact hcne ((he1.symm.trans hl1).trans (hl2.symm.trans he2))
    · rintro rfl
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
      have hsub2 : ({ceBox23, ceBox34} : Finset (DiscPoint 2)) ⊆
          ceBox24.childrenFinset.filter fun ch => ∃ x ∈ S, DiscPoint.IsAncestorOrEq ch x := by
        intro ch hch
        rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff]
        rcases Finset.mem_insert.mp hch with rfl | hch'
        · exact ⟨ceBox24_parent_box23, ceExtra k,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)),
            ceBox23_isAncestorOrEq_ceExtra k⟩
        · rw [Finset.mem_singleton.mp hch']
          exact ⟨ceBox24_parent_box34, cePt 0,
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))),
            ceBox34_isAncestorOrEq_cePt 0⟩
      have hcard2 : ({ceBox23, ceBox34} : Finset (DiscPoint 2)).card = 2 :=
        Finset.card_pair ceBox23_ne_ceBox34
      have hle := Finset.card_le_card hsub2
      omega
  have hBox24_ch : ceBox24.childrenFinset = {ceBox23, ceBox34} := by
    ext ch
    simp only [DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hpar
      have hlev : ch.level = -3 := by
        have := congrArg DiscPoint.level hpar; simp only [DiscPoint.parent_level, ceBox24] at this
        omega
      have hc := congrArg (fun p => p.coord 0) hpar
      rw [DiscPoint.parent_coord] at hc; simp only [ceBox24] at hc
      have hcases : ch.coord 0 = 2 ∨ ch.coord 0 = 3 := by omega
      rcases hcases with h2 | h3
      · left; ext r
        · fin_cases r; exact h2
        · exact hlev
      · right; ext r
        · fin_cases r; exact h3
        · exact hlev
    · rintro (rfl | rfl)
      · exact ceBox24_parent_box23
      · exact ceBox24_parent_box34
  have hP_card_ge2 : 2 ≤ P.card := by
    have hne : ceExtra k ≠ cePt 0 := by
      intro h; have := congrArg DiscPoint.level h; simp [ceExtra, cePt] at this; omega
    have hsub : ({ceExtra k, cePt 0} : Finset (DiscPoint 2)) ⊆ P := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_insert_self ..
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hcard2 : ({ceExtra k, cePt 0} : Finset (DiscPoint 2)).card = 2 := Finset.card_pair hne
    have hle := Finset.card_le_card hsub
    omega
  let T : CompressedQuadtree 2 :=
    { root := ceRoot
      points := P
      points_sub := hP_sub
      skeleton := S
      nodes := N
      root_mem_skeleton := Finset.mem_insert_self ..
      points_subset_skeleton := fun p hp => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
      skeleton_sub := hS_sub
      skeleton_lca_closed := hS_lca
      skeleton_nonempty_of_ne_root := fun ν hν hne => by
        rcases Finset.mem_insert.mp hν with rfl | hν1
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp hν1 with rfl | hνP
          · exact ⟨ceExtra k, Finset.mem_insert_self .., hBox24_P _ (Finset.mem_insert_self ..)⟩
          · exact ⟨ν, hνP, DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩
      skeleton_card_le := by
        have h1 := Finset.card_insert_le ceRoot (insert ceBox24 P)
        have h2 := Finset.card_insert_le ceBox24 P
        dsimp only [S]; omega
      nodes_eq := by
        rw [hS_ord, Finset.singleton_biUnion, hBox24_ch]
        ext x; simp [N]
      sortedNodes := sortedKeysOfFinset N
      sortedNodes_strict := sortedKeysOfFinset_strict N
      sortedNodes_mem := sortedKeysOfFinset_mem N
      sortedPoints := sortedKeysOfFinset P
      sortedPoints_strict := sortedKeysOfFinset_strict P
      sortedPoints_mem := sortedKeysOfFinset_mem P }
  exact ⟨T, rfl, rfl, rfl⟩

private theorem ceAdj2_cePt_comp_of {k j : ℕ} (hj : j < k)
    (Q : CompressedQuadtree 2)
    (hmem : cePt j ∈ Q.nodes) (hnext : cePt (j + 1) ∈ Q.points)
    (hsubQ : Q.points ⊆ ceAdj2P' k) :
    Q.IsCompressed (cePt j) := by
  let chL : DiscPoint 2 :=
    { coord := fun _ => (6 * 2 ^ (3 * j + 1) : ℤ), level := -((3 * j + 5 : ℕ) : ℤ) }
  have hchL_par : chL.parent = cePt j := by
    ext r
    · rw [DiscPoint.parent_coord]; simp only [chL, cePt]
      have : (6 * 2 ^ (3 * j + 1) : ℤ) = 2 * (3 * 2 ^ (3 * j + 1) : ℤ) := by ring
      rw [this]; omega
    · simp [chL, cePt]; omega
  have hall_in_chL : ∀ w ∈ ceAdj2P' k, DiscPoint.IsAncestor (cePt j) w →
      DiscPoint.IsAncestorOrEq chL w := by
    intro w hw hanc
    have hw_lt : w.level < -((3 * j + 4 : ℕ) : ℤ) := hanc.level_lt
    have hnot_ex_nbr : ∀ z : DiscPoint 2,
        (z = ceExtra k ∨ DiscPoint.IsHorizNeighbor (ceExtra k) z) →
        ¬ DiscPoint.IsAncestor (cePt j) z := by
      intro z hz hza
      have hz_lev : z.level = -((3 * k + 6 : ℕ) : ℤ) := by
        rcases hz with rfl | hn
        · rfl
        · exact hn.1.symm
      have hz_c : z.coord 0 ≤ 3 * 2 ^ (3 * k + 3) - 3 := by
        rcases hz with rfl | hn
        · simp [ceExtra]; omega
        · have hd := (DiscPoint.horizDist_le_iff.mp
            (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mp hn).2.le) 0
          simp only [ceExtra] at hd; omega
      have hlt : z.coord 0 < (3 * 2 ^ (3 * j + 1) : ℤ) *
          (2 ^ ((cePt j).level - z.level).toNat : ℤ) := by
        have hto : ((cePt j).level - z.level).toNat = 3 * (k - j) + 2 := by
          simp only [cePt, hz_lev]; omega
        rw [hto]
        have hpow : (3 * 2 ^ (3 * j + 1) : ℤ) * (2 ^ (3 * (k - j) + 2) : ℤ) =
            3 * 2 ^ (3 * k + 3) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
        omega
      exact not_cePt_isAncestorOrEq_of_coord_lt hza.level_lt.le hlt
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mpr (Or.inr hza))
    unfold ceAdj2P' at hw
    rw [Finset.mem_union] at hw
    rcases hw with hP | hN
    · unfold ceAdj2P at hP
      rcases Finset.mem_insert.mp hP with rfl | hP0
      · exact absurd hanc (hnot_ex_nbr _ (Or.inl rfl))
      · rw [Finset.mem_image] at hP0; obtain ⟨m, -, rfl⟩ := hP0
        have hlt_jm : j < m := by simp only [cePt] at hw_lt; omega
        exact cePt_leftChild_isAncestor hlt_jm
    · rw [Finset.mem_filter, Finset.mem_biUnion] at hN
      obtain ⟨⟨u, hu, hnbr⟩, _⟩ := hN
      have huN : u ∈ ceAdj2N k := (Finset.mem_filter.mp hu).1
      have hnbr' := DiscPoint.mem_horizNeighborFinset_iff.mp hnbr
      have hu_lt : u.level < -((3 * j + 4 : ℕ) : ℤ) := by rw [hnbr'.1]; exact hw_lt
      unfold ceAdj2N ceAdj2P at huN
      rcases Finset.mem_insert.mp huN with rfl | hu1
      · simp [ceBox23] at hu_lt; omega
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · simp [ceBox34] at hu_lt; omega
        · rcases Finset.mem_insert.mp hu2 with rfl | hu3
          · simp [ceRoot] at hu_lt; omega
          · rcases Finset.mem_insert.mp hu3 with rfl | huP
            · simp [ceBox24] at hu_lt; omega
            · rcases Finset.mem_insert.mp huP with rfl | hu0
              · exact absurd hanc (hnot_ex_nbr w (Or.inr hnbr'))
              · rw [Finset.mem_image] at hu0; obtain ⟨m, -, rfl⟩ := hu0
                have hlt_jm : j < m := by simp only [cePt] at hu_lt; omega
                have hd := (DiscPoint.horizDist_le_iff.mp
                  (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mp hnbr').2.le) 0
                simp only [cePt] at hd
                have hwc_le : w.coord 0 ≤ 3 * 2 ^ (3 * m + 1) + 1 := by omega
                have hw_lev : w.level = -((3 * m + 4 : ℕ) : ℤ) := hnbr'.1.symm
                have hlt_mid : w.coord 0 < (6 * 2 ^ (3 * j + 1) + 1 : ℤ) *
                    (2 ^ ((-((3 * j + 5 : ℕ) : ℤ) - w.level).toNat) : ℤ) := by
                  have hto : (-((3 * j + 5 : ℕ) : ℤ) - w.level).toNat = 3 * (m - j) - 1 := by
                    omega
                  rw [hto]
                  have h4 : (4 : ℤ) ≤ (2 ^ (3 * (m - j) - 1) : ℤ) := by
                    have : (2 ^ 2 : ℤ) ≤ (2 ^ (3 * (m - j) - 1) : ℤ) := by
                      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega)
                    linarith
                  have hmul : (6 * 2 ^ (3 * j + 1) : ℤ) * (2 ^ (3 * (m - j) - 1) : ℤ) =
                      3 * 2 ^ (3 * m + 1) := by
                    have : (2 : ℤ) * (2 ^ (3 * j + 1) : ℤ) * (2 ^ (3 * (m - j) - 1) : ℤ) =
                        2 ^ (1 + (3 * j + 1) + (3 * (m - j) - 1)) := by
                      rw [← pow_succ', ← pow_add]; congr 1; omega
                    have hexp : 1 + (3 * j + 1) + (3 * (m - j) - 1) = 3 * m + 1 := by omega
                    rw [hexp] at this
                    linarith
                  linarith
                have hce := congrArg (fun q => q.coord 0)
                  (DiscPoint.isAncestor_iff_level_lt.mp hanc).2
                rw [DiscPoint.ancestor_coord] at hce
                simp only [cePt] at hce
                set d := (-((3 * j + 5 : ℕ) : ℤ) - w.level).toNat
                have hd1 : (-((3 * j + 4 : ℕ) : ℤ) - w.level).toNat = d + 1 := by omega
                rw [hd1] at hce
                have hpow : (0 : ℤ) < (2 ^ d : ℤ) := by positivity
                have hge : (6 * 2 ^ (3 * j + 1) : ℤ) * (2 ^ d : ℤ) ≤ w.coord 0 := by
                  have h1 : (3 * 2 ^ (3 * j + 1) : ℤ) * (2 ^ (d + 1) : ℤ) ≤ w.coord 0 :=
                    (Int.le_ediv_iff_mul_le (by positivity)).mp hce.ge
                  have h2 : (3 * 2 ^ (3 * j + 1) : ℤ) * (2 ^ (d + 1) : ℤ) =
                      (6 * 2 ^ (3 * j + 1) : ℤ) * (2 ^ d : ℤ) := by ring
                  linarith
                rw [DiscPoint.isAncestorOrEq_iff]
                refine ⟨by simp [chL]; omega, ?_⟩
                ext r
                · fin_cases r
                  rw [DiscPoint.ancestor_coord]
                  simp only [chL]
                  have h1 : (6 * 2 ^ (3 * j + 1) : ℤ) ≤ w.coord 0 / (2 ^ d : ℤ) :=
                    (Int.le_ediv_iff_mul_le hpow).mpr hge
                  have h2 : w.coord 0 / (2 ^ d : ℤ) < (6 * 2 ^ (3 * j + 1) + 1 : ℤ) :=
                    (Int.ediv_lt_iff_lt_mul hpow).mpr hlt_mid
                  change w.coord 0 / (2 ^ d : ℤ) = 6 * 2 ^ (3 * j + 1)
                  omega
                · simp [chL]; omega
  rw [Q.isCompressed_iff, Q.nonEmptyChildCount_eq_points hmem]
  refine ⟨hmem, ?_⟩
  have hfilt_eq : ((cePt j).childrenFinset.filter fun ch =>
      ∃ w ∈ Q.points, DiscPoint.IsAncestorOrEq ch w) = {chL} := by
    ext ch
    simp only [Finset.mem_filter, Finset.mem_singleton, DiscPoint.mem_childrenFinset_iff,
      DiscPoint.isChild_iff]
    constructor
    · rintro ⟨hpar, w, hw, hchw⟩
      have hanc : DiscPoint.IsAncestor (cePt j) w :=
        (DiscPoint.isAncestorOrEq_iff_eq_or_isAncestor.mp
          ((hpar ▸ DiscPoint.isAncestorOrEq_of_parent ch).trans hchw)).resolve_left
          (fun h => by
            have := (DiscPoint.isAncestorOrEq_iff.mp hchw).1
            have hl : ch.level = (cePt j).level - 1 := by rw [← hpar]; simp
            rw [← h] at this; omega)
      have hchL := hall_in_chL w (hsubQ hw) hanc
      have hlev : ch.level = chL.level := by
        have hl := congrArg DiscPoint.level hpar
        simp only [DiscPoint.parent_level, cePt, chL] at hl ⊢; omega
      have h1 := (DiscPoint.isAncestorOrEq_iff.mp hchw).2
      have h2 := (DiscPoint.isAncestorOrEq_iff.mp hchL).2
      rw [hlev] at h1
      exact h1.symm.trans h2
    · rintro rfl
      exact ⟨hchL_par, cePt (j + 1), hnext, cePt_leftChild_isAncestor (Nat.lt_succ_self j)⟩
  rw [hfilt_eq, Finset.card_singleton]

private theorem ceAdj2_wk_comp_and_child (k : ℕ) (T' : CompressedQuadtree 2)
    (hT'_pts : T'.points = ceAdj2P' k) :
    T'.IsCompressed (ceLeft k) ∧ T'.compChild (ceLeft k) = ceLeftL k := by
  have hP_sub_P' : ceAdj2P k ⊆ ceAdj2P' k := by
    unfold ceAdj2P'; exact Finset.subset_union_left
  have hwk_in_P' : ceLeft k ∈ ceAdj2P' k := by
    unfold ceAdj2P'; rw [Finset.mem_union]; right; rw [Finset.mem_filter]
    refine ⟨?_, ceRoot_isAncestorOrEq_ceLeft k⟩
    rw [Finset.mem_biUnion]
    have hpk : cePt k ∈ ceAdj2P k := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hpkN : cePt k ∈ ceAdj2N k :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hpk)))
    exact ⟨cePt k, Finset.mem_filter.mpr ⟨hpkN,
      ⟨cePt k, hpk, DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩⟩,
      DiscPoint.mem_horizNeighborFinset_iff.mpr (ceLeft_isHorizNeighbor_cePt k)⟩
  have hwk_in_T' : ceLeft k ∈ T'.nodes := T'.points_subset_nodes (hT'_pts ▸ hwk_in_P')
  have hExR_in_P' : ceExtraR k ∈ ceAdj2P' k := by
    unfold ceAdj2P'; rw [Finset.mem_union]; right; rw [Finset.mem_filter]
    refine ⟨?_, (ceRoot_isAncestorOrEq_ceLeft k).trans (ceLeft_isAncestorOrEq_ceExtraR k)⟩
    rw [Finset.mem_biUnion]
    have hexN : ceExtra k ∈ ceAdj2N k :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))))
    exact ⟨ceExtra k, Finset.mem_filter.mpr ⟨hexN,
      ⟨ceExtra k, Finset.mem_insert_self .., DiscPoint.isAncestorOrEq_of_ancestor _ 0⟩⟩,
      DiscPoint.mem_horizNeighborFinset_iff.mpr (ceExtra_isHorizNeighbor_ceExtraR k)⟩
  have hwk_comp : T'.IsCompressed (ceLeft k) := by
    rw [T'.isCompressed_iff, T'.nonEmptyChildCount_eq_points hwk_in_T']
    refine ⟨hwk_in_T', ?_⟩
    have hfilt_eq : ((ceLeft k).childrenFinset.filter fun ch =>
        ∃ w ∈ T'.points, DiscPoint.IsAncestorOrEq ch w) = {ceLeftL k} := by
      ext ch
      simp only [Finset.mem_filter, Finset.mem_singleton, DiscPoint.mem_childrenFinset_iff,
        DiscPoint.isChild_iff]
      constructor
      · rintro ⟨hpar, w, hw, hchw⟩
        rw [hT'_pts] at hw
        have hch_lev : ch.level = -((3 * k + 5 : ℕ) : ℤ) := by
          have hl := congrArg DiscPoint.level hpar
          simp only [DiscPoint.parent_level, ceLeft] at hl; omega
        have hw_lt : w.level < -((3 * k + 4 : ℕ) : ℤ) := by
          have := (DiscPoint.isAncestorOrEq_iff.mp hchw).1; omega
        have hw_from_ex : w = ceExtra k ∨ DiscPoint.IsHorizNeighbor (ceExtra k) w := by
          unfold ceAdj2P' at hw
          rw [Finset.mem_union] at hw
          rcases hw with hP | hN
          · unfold ceAdj2P at hP
            rcases Finset.mem_insert.mp hP with rfl | hP0
            · exact Or.inl rfl
            · rw [Finset.mem_image] at hP0; obtain ⟨j, hj, rfl⟩ := hP0
              rw [Finset.mem_range] at hj; simp only [cePt] at hw_lt; omega
          · rw [Finset.mem_filter, Finset.mem_biUnion] at hN
            obtain ⟨⟨u, hu, hnbr⟩, _⟩ := hN
            have huN : u ∈ ceAdj2N k := (Finset.mem_filter.mp hu).1
            have hu_lev : u.level = w.level := (DiscPoint.mem_horizNeighborFinset_iff.mp hnbr).1
            have hu_eq : u = ceExtra k := by
              unfold ceAdj2N ceAdj2P at huN
              rcases Finset.mem_insert.mp huN with rfl | hu1
              · simp [ceBox23] at hu_lev; omega
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · simp [ceBox34] at hu_lev; omega
                · rcases Finset.mem_insert.mp hu2 with rfl | hu3
                  · simp [ceRoot] at hu_lev; omega
                  · rcases Finset.mem_insert.mp hu3 with rfl | huP
                    · simp [ceBox24] at hu_lev; omega
                    · rcases Finset.mem_insert.mp huP with rfl | hu0
                      · rfl
                      · rw [Finset.mem_image] at hu0; obtain ⟨j, hj, rfl⟩ := hu0
                        rw [Finset.mem_range] at hj; simp [cePt] at hu_lev; omega
            exact Or.inr (hu_eq ▸ DiscPoint.mem_horizNeighborFinset_iff.mp hnbr)
        have hch_eq_parent : ch = w.parent := by
          have hw_lev : w.level = -((3 * k + 6 : ℕ) : ℤ) := by
            rcases hw_from_ex with rfl | hn
            · rfl
            · exact hn.1.symm
          have h1 := (DiscPoint.isAncestorOrEq_iff.mp hchw).2
          have hto : (ch.level - w.level).toNat = 1 := by omega
          rw [hto, DiscPoint.ancestor_one] at h1
          exact h1.symm
        rcases hw_from_ex with rfl | hnbr
        · exact hch_eq_parent.trans (ceExtra_parent_eq k)
        · have hd := (DiscPoint.horizDist_le_iff.mp
            (DiscPoint.isHorizNeighbor_iff_horizDist_eq_one.mp hnbr).2.le) 0
          have hwc_cases : w.coord 0 = 3 * 2 ^ (3 * k + 3) - 5 ∨
              w.coord 0 = 3 * 2 ^ (3 * k + 3) - 3 := by
            have hne : w.coord 0 ≠ (ceExtra k).coord 0 := fun h => hnbr.2.1 (by
              ext r
              · fin_cases r; exact h.symm
              · exact hnbr.1)
            simp only [ceExtra] at hd hne; omega
          rcases hwc_cases with hL | hR
          · exfalso
            have hgp : w.parent.parent = ceLeft k := by rw [← hch_eq_parent, hpar]
            have hc := congrArg (fun p => p.coord 0) hgp
            rw [DiscPoint.parent_coord, DiscPoint.parent_coord, hL] at hc
            simp only [ceLeft] at hc
            have h4 : (3 * 2 ^ (3 * k + 3) - 5 : ℤ) = 4 * (3 * 2 ^ (3 * k + 1) - 2) + 3 := by ring
            rw [h4] at hc; omega
          · have hw_eq : w = ceExtraR k := by
              ext r
              · fin_cases r; exact hR
              · exact hnbr.1.symm
            rw [hch_eq_parent, hw_eq, ceExtraR_parent_eq]
      · rintro rfl
        exact ⟨ceLeftL_parent_eq k, ceExtra k, hT'_pts ▸ hP_sub_P' (Finset.mem_insert_self ..),
          ceExtra_parent_eq k ▸ DiscPoint.isAncestorOrEq_of_parent _⟩
    rw [hfilt_eq, Finset.card_singleton]
  refine ⟨hwk_comp, ?_⟩
  have hspec := T'.compChild_spec hwk_comp
  have hEx_ne : ceExtra k ≠ ceExtraR k := by
    intro h; have := congrArg (fun p => p.coord 0) h; simp [ceExtra, ceExtraR] at this
  have hwL_sk : ceLeftL k ∈ T'.skeleton := by
    have h1 : ceExtra k ∈ T'.skeleton :=
      T'.points_subset_skeleton (hT'_pts ▸ hP_sub_P' (Finset.mem_insert_self ..))
    have h2 : ceExtraR k ∈ T'.skeleton :=
      T'.points_subset_skeleton (hT'_pts ▸ hExR_in_P')
    exact T'.skeleton_lca_closed _ h1 _ h2 (ceLeftL k)
      (cellLCA_eq_of_distinct_children (ceExtra_parent_eq k) (ceExtraR_parent_eq k) hEx_ne
        (DiscPoint.isAncestorOrEq_of_ancestor _ 0) (DiscPoint.isAncestorOrEq_of_ancestor _ 0))
  have hanc := hspec.2.2 (ceLeftL k) (T'.skeleton_subset_nodes hwL_sk)
    (ceLeftL_parent_eq k ▸ DiscPoint.isAncestor_of_parent _)
  have l1 := (DiscPoint.isAncestorOrEq_iff.mp hanc).1
  have l2 := hspec.2.1.level_lt
  have hlevL : (ceLeftL k).level = (ceLeft k).level - 1 := by
    rw [← ceLeftL_parent_eq k]; simp
  have h0 : ((T'.compChild (ceLeft k)).level - (ceLeftL k).level).toNat = 0 := by omega
  have heq := (DiscPoint.isAncestorOrEq_iff.mp hanc).2
  rw [h0, DiscPoint.ancestor_zero] at heq
  exact heq.symm

/-- **Verified Case-1 disproof of literal Lemma `lem:adj2` (`main.tex:1118-1122`)**:
For every `k : ℕ`, there exist a finite nonempty `P ⊂ 𝒟^2` satisfying `x(P) ⊂ [1/4, 1/2]`, its
exact minimal compressed quadtree `T`, its exact paper refinement `T'` (`main.tex:1071-1078`), and
a compressed node `ν'` of `T'` such that at least `k` distinct nodes `ν` are compressed in **both**
`T` and `T'` with outer boxes `ν.cellProj` (`𝒞_x(ν)`) adjacent to `T'.geomRegion ν'` (`rg(ν')`). -/
theorem lem_adj2_literal_counterexample (k : ℕ) :
    ∃ (P : Finset (DiscPoint 2)) (T T' : CompressedQuadtree 2) (ν' : DiscPoint 2)
      (A : Finset (DiscPoint 2)),
      P.Nonempty ∧
      (∀ p ∈ P, ∀ r : Fin 1, (1 : ℝ) / 4 ≤ p.toPoincare.horiz r ∧ p.toPoincare.horiz r ≤ 1 / 2) ∧
      T.root = ceRoot ∧ T.points = P ∧
      T'.root = ceRoot ∧
      T'.points = P ∪
        ((T.nodes.filter fun u => ∃ p ∈ T.points, DiscPoint.IsAncestorOrEq u p).biUnion
          DiscPoint.horizNeighborFinset).filter (fun w => DiscPoint.IsAncestorOrEq ceRoot w) ∧
      IsRefinementOf T' T ∧
      T'.IsCompressed ν' ∧
      A ⊆ T.nodes ∧ k ≤ A.card ∧
      ∀ ν ∈ A, T.IsCompressed ν ∧ T'.IsCompressed ν ∧
        RegionsAdjacent ν.cellProj (T'.geomRegion ν') := by
  have hP_ne : (ceAdj2P k).Nonempty := ⟨ceExtra k, Finset.mem_insert_self ..⟩
  have hP_sub : ∀ p ∈ ceAdj2P k, DiscPoint.IsAncestorOrEq ceRoot p := by
    intro p hp; unfold ceAdj2P at hp
    rcases Finset.mem_insert.mp hp with rfl | hp0
    · exact ceRoot_isAncestorOrEq_ceExtra k
    · rw [Finset.mem_image] at hp0; obtain ⟨j, -, rfl⟩ := hp0
      exact ceRoot_isAncestorOrEq_cePt j
  obtain ⟨T, hT_root, hT_pts, hT_nodes⟩ := ceAdj2_build_base k
  have hP'_sub : ∀ p ∈ (ceAdj2P' k).toList, DiscPoint.IsAncestorOrEq ceRoot p := by
    intro p hp; rw [Finset.mem_toList] at hp; unfold ceAdj2P' at hp
    rw [Finset.mem_union] at hp
    rcases hp with h1 | h2
    · exact hP_sub p h1
    · exact (Finset.mem_filter.mp h2).2
  obtain ⟨T', hT'_root, hT'_pts⟩ :
      ∃ T' : CompressedQuadtree 2, T'.root = ceRoot ∧ T'.points = ceAdj2P' k :=
    ⟨(buildCompressedQuadtreeM ceRoot (ceAdj2P' k).toList hP'_sub).ret,
      buildCompressedQuadtreeM_root ceRoot (ceAdj2P' k).toList hP'_sub,
      by rw [buildCompressedQuadtreeM_points, Finset.toList_toFinset]⟩
  have hP_sub_P' : ceAdj2P k ⊆ ceAdj2P' k := by
    unfold ceAdj2P'; exact Finset.subset_union_left
  -- `T'` is a refinement of `T`.
  have href : IsRefinementOf T' T := by
    have hEx_in_T' : ceExtra k ∈ T'.points :=
      hT'_pts ▸ hP_sub_P' (Finset.mem_insert_self ..)
    have hPt0_in_T' : cePt 0 ∈ T'.points :=
      hT'_pts ▸ hP_sub_P' (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))))
    have hBox24_in : ceBox24 ∈ T'.skeleton :=
      T'.skeleton_lca_closed _ (T'.points_subset_skeleton hEx_in_T')
        _ (T'.points_subset_skeleton hPt0_in_T') ceBox24
        (cellLCA_eq_of_distinct_children ceBox24_parent_box23 ceBox24_parent_box34
          ceBox23_ne_ceBox34 (ceBox23_isAncestorOrEq_ceExtra k) (ceBox34_isAncestorOrEq_cePt 0))
    have hBox24_ord : T'.IsOrdinary ceBox24 := by
      rw [T'.isOrdinary_iff, T'.nonEmptyChildCount_eq]
      refine ⟨T'.skeleton_subset_nodes hBox24_in, ?_⟩
      have hsub2 : ({ceBox23, ceBox34} : Finset (DiscPoint 2)) ⊆
          ceBox24.childrenFinset.filter fun ch =>
            ∃ x ∈ T'.skeleton, DiscPoint.IsAncestorOrEq ch x := by
        intro ch hch
        rw [Finset.mem_filter, DiscPoint.mem_childrenFinset_iff, DiscPoint.isChild_iff]
        rcases Finset.mem_insert.mp hch with rfl | hch'
        · exact ⟨ceBox24_parent_box23, ceExtra k,
            T'.points_subset_skeleton hEx_in_T', ceBox23_isAncestorOrEq_ceExtra k⟩
        · rw [Finset.mem_singleton.mp hch']
          exact ⟨ceBox24_parent_box34, cePt 0,
            T'.points_subset_skeleton hPt0_in_T', ceBox34_isAncestorOrEq_cePt 0⟩
      have hcard2 : ({ceBox23, ceBox34} : Finset (DiscPoint 2)).card = 2 :=
        Finset.card_pair ceBox23_ne_ceBox34
      have hle := Finset.card_le_card hsub2
      omega
    rw [isRefinementOf_iff]
    refine ⟨fun u hu _ => ?_, fun u hu hne w hw hroot => ?_⟩
    · rw [hT_nodes] at hu; unfold ceAdj2N at hu
      rcases Finset.mem_insert.mp hu with rfl | hu1
      · exact T'.children_subset_nodes_of_isOrdinary hBox24_ord
          (DiscPoint.mem_childrenFinset_iff.mpr (DiscPoint.isChild_iff.mpr ceBox24_parent_box23))
      · rcases Finset.mem_insert.mp hu1 with rfl | hu2
        · exact T'.children_subset_nodes_of_isOrdinary hBox24_ord
            (DiscPoint.mem_childrenFinset_iff.mpr (DiscPoint.isChild_iff.mpr ceBox24_parent_box34))
        · rcases Finset.mem_insert.mp hu2 with rfl | hu3
          · rw [← hT'_root]; exact T'.root_mem_nodes
          · rcases Finset.mem_insert.mp hu3 with rfl | huP
            · exact T'.skeleton_subset_nodes hBox24_in
            · exact T'.points_subset_nodes (hT'_pts ▸ hP_sub_P' huP)
    · apply T'.points_subset_nodes
      rw [hT'_pts]; unfold ceAdj2P'
      rw [Finset.mem_union]; right; rw [Finset.mem_filter]
      rw [hT'_root] at hroot; rw [hT_nodes] at hu; rw [hT_pts] at hne
      refine ⟨?_, hroot⟩
      rw [Finset.mem_biUnion]
      exact ⟨u, Finset.mem_filter.mpr ⟨hu, hne⟩, hw⟩
  -- `ceLeft k` is compressed in `T'` with `T'.compChild (ceLeft k) = ceLeftL k`!
  obtain ⟨hwk_comp, hwk_cc⟩ := ceAdj2_wk_comp_and_child k T' hT'_pts
  -- Every `cePt j` (`j < k`) is compressed in BOTH `T` and `T'`!
  have hce_comp_both : ∀ j < k, T.IsCompressed (cePt j) ∧ T'.IsCompressed (cePt j) := by
    intro j hj
    have hpj : cePt j ∈ ceAdj2P k := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    have hnextP : cePt (j + 1) ∈ ceAdj2P k := Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))
    exact ⟨ceAdj2_cePt_comp_of hj T (T.points_subset_nodes (hT_pts ▸ hpj)) (hT_pts ▸ hnextP)
        (hT_pts ▸ hP_sub_P'),
      ceAdj2_cePt_comp_of hj T' (T'.points_subset_nodes (hT'_pts ▸ hP_sub_P' hpj))
        (hT'_pts ▸ hP_sub_P' hnextP) (hT'_pts ▸ Finset.Subset.refl _)⟩
  refine ⟨ceAdj2P k, T, T', ceLeft k, (Finset.range k).image cePt,
    hP_ne, ?_, hT_root, hT_pts, hT'_root, by rw [hT'_pts, hT_nodes, hT_pts]; rfl,
    href, hwk_comp, ?_, ?_, ?_⟩
  · intro p hp r; unfold ceAdj2P at hp
    rcases Finset.mem_insert.mp hp with rfl | hp0
    · exact ceExtra_in_quarter_half k r
    · rw [Finset.mem_image] at hp0; obtain ⟨j, -, rfl⟩ := hp0
      exact cePt_in_quarter_half j r
  · intro ν hν; rw [Finset.mem_image] at hν; obtain ⟨j, hj, rfl⟩ := hν
    exact ((T.isCompressed_iff _).mp (hce_comp_both j (Finset.mem_range.mp hj)).1).1
  · rw [Finset.card_image_of_injective _ cePt_injective, Finset.card_range]
  · have hreg : T'.geomRegion (ceLeft k) = (ceLeft k).cellProj \ (ceLeftL k).cellProj := by
      rw [T'.geomRegion_of_isCompressed hwk_comp, hwk_cc]
    intro ν hν; rw [Finset.mem_image] at hν; obtain ⟨j, hj, rfl⟩ := hν
    obtain ⟨hco1, hco2⟩ := hce_comp_both j (Finset.mem_range.mp hj)
    rw [hreg]
    exact ⟨hco1, hco2, regionsAdjacent_cePt_ceLeft_diff_ceLeftL j k⟩

end Papers.arxiv_2402_14604
