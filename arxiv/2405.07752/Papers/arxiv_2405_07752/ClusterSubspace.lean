module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Fernandez, Matteo Tanzi,
   "Feedback-delay dependence of the stability of cluster periodic orbits in populations of
   degrade-and-fire oscillators with common activator", arXiv:2405.07752 (v1),
   https://arxiv.org/abs/2405.07752v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2405_07752.Lipschitz
public import Papers.arxiv_2405_07752.SyncMap

/-!
# Partially Synchronized Cluster Subspaces, Smearing, and Scaling (Section 4.1)

This module formalizes cluster distributions, contiguous block assignments, cluster embeddings,
cluster-smearing perturbations, and uniform cluster scaling for Section 4 (`S-PARTSYNC`) of
Bastien Fernandez and Matteo Tanzi, *Feedback-delay dependence of the stability of cluster periodic
orbits in populations of degrade-and-fire oscillators with common activator* (`arXiv:2405.07752v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_07752.ClusterDist`: partition `{n_k}_{k=1}^K` of `N` into `K` non-empty
  clusters.
* `Papers.arxiv_2405_07752.clusterPrefix`, `Papers.arxiv_2405_07752.clusterAssign`,
  `Papers.arxiv_2405_07752.clusterRep`, `Papers.arxiv_2405_07752.clusterExpand`:
  contiguous cluster assignment and subspace embedding.
* `Papers.arxiv_2405_07752.IsSmearing`, `Papers.arxiv_2405_07752.exists_smearing_iff`:
  cluster-smearing refinements splitting cluster `K - 1`.
* `Papers.arxiv_2405_07752.clusterScale`: uniform population scaling `{q n_k}_{k=1}^K`.
-/

public section

namespace Papers.arxiv_2405_07752

open MeasureTheory Filter Set intervalIntegral Topology
open scoped NNReal

/-! ### Cluster Distributions, Contiguous Block Assignment, Smearing, and Scaling -/

/-- Cluster distribution `{n_k}_{k=1}^K` partitioning `N` oscillators into `K` non-empty
clusters of sizes `sizes k > 0` summing to `N`. -/
@[ext]
structure ClusterDist (N K : ℕ) where
  /-- Size `n_k` of each cluster `k : Fin K`. -/
  sizes : Fin K → ℕ
  /-- Every cluster is non-empty. -/
  pos : ∀ k : Fin K, 0 < sizes k
  /-- Cluster sizes sum to the total population size `N`. -/
  sum_eq : ∑ k : Fin K, sizes k = N

theorem ClusterDist.N_pos {N K : ℕ} (c : ClusterDist N K) (hK : 0 < K) : 0 < N := by
  rw [← c.sum_eq]; exact Finset.sum_pos (fun k _ ↦ c.pos k) ⟨⟨0, hK⟩, Finset.mem_univ _⟩

theorem ClusterDist.sizes_le_N {N K : ℕ} (c : ClusterDist N K) (k : Fin K) : c.sizes k ≤ N :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans_eq c.sum_eq

theorem ClusterDist.K_le_N {N K : ℕ} (c : ClusterDist N K) : K ≤ N := by
  calc K = ∑ _k : Fin K, 1 := by simp
    _ ≤ ∑ k : Fin K, c.sizes k := Finset.sum_le_sum fun k _ ↦ c.pos k
    _ = N := c.sum_eq

/-- Prefix sum `∑_{j < k} c.sizes j` giving the starting oscillator index of cluster `k`. -/
def clusterPrefix {N K : ℕ} (c : ClusterDist N K) (k : ℕ) : ℕ :=
  ∑ j : Fin K, if (j : ℕ) < k then c.sizes j else 0

theorem clusterPrefix_def {N K : ℕ} (c : ClusterDist N K) (k : ℕ) :
    clusterPrefix c k = ∑ j : Fin K, if (j : ℕ) < k then c.sizes j else 0 := by rfl

@[simp]
theorem clusterPrefix_zero {N K : ℕ} (c : ClusterDist N K) : clusterPrefix c 0 = 0 := by
  simp [clusterPrefix_def]

@[simp]
theorem clusterPrefix_K {N K : ℕ} (c : ClusterDist N K) : clusterPrefix c K = N := by
  rw [clusterPrefix_def]; exact (Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]).trans c.sum_eq

theorem clusterPrefix_succ {N K : ℕ} (c : ClusterDist N K) {k : ℕ} (hk : k < K) :
    clusterPrefix c (k + 1) = clusterPrefix c k + c.sizes ⟨k, hk⟩ := by
  have h : ∀ j : Fin K, (if (j : ℕ) < k + 1 then c.sizes j else 0) =
      (if (j : ℕ) < k then c.sizes j else 0) + (if j = ⟨k, hk⟩ then c.sizes j else 0) :=
    fun j ↦ by
      by_cases hlt : (j : ℕ) < k
      · simp [hlt, Nat.lt_succ_of_lt hlt, Fin.ext_iff, hlt.ne]
      · by_cases heq : j = ⟨k, hk⟩
        · subst heq; simp
        · simp [hlt, heq, show ¬ (j : ℕ) < k + 1 by simp [Fin.ext_iff] at heq; omega]
  rw [clusterPrefix_def, clusterPrefix_def, Finset.sum_congr rfl fun j _ ↦ h j,
    Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem clusterPrefix_mono {N K : ℕ} (c : ClusterDist N K) : Monotone (clusterPrefix c) := by
  intro _ _ hab; rw [clusterPrefix_def, clusterPrefix_def]
  exact Finset.sum_le_sum fun j _ ↦ by
    split_ifs <;> first | exact le_rfl | exact Nat.zero_le _ | omega

theorem clusterPrefix_lt_of_lt {N K : ℕ} (c : ClusterDist N K) {a b : ℕ}
    (hab : a < b) (hb : b ≤ K) : clusterPrefix c a < clusterPrefix c b :=
  (by rw [clusterPrefix_succ c (hab.trans_le hb)]
      exact Nat.lt_add_of_pos_right (c.pos ⟨a, hab.trans_le hb⟩) :
    clusterPrefix c a < clusterPrefix c (a + 1)).trans_le (clusterPrefix_mono c hab)

theorem clusterPrefix_strictMono {N K : ℕ} (c : ClusterDist N K) :
    StrictMono (fun k : Fin (K + 1) ↦ clusterPrefix c k.1) := fun _ b hab ↦
  clusterPrefix_lt_of_lt c hab (Nat.le_of_lt_succ b.isLt)

theorem clusterPrefix_lt_N {N K : ℕ} (c : ClusterDist N K) (k : Fin K) :
    clusterPrefix c k.1 < N :=
  (clusterPrefix_lt_of_lt c k.isLt le_rfl).trans_eq (clusterPrefix_K c)

private theorem existsUnique_clusterBlock {N K : ℕ} (c : ClusterDist N K) (i : Fin N) :
    ∃! k : Fin K, clusterPrefix c k.1 ≤ i.1 ∧ i.1 < clusterPrefix c (k.1 + 1) := by
  classical
  have hK : 0 < K := by
    by_contra h0; obtain rfl : K = 0 := by omega
    have := c.sum_eq; simp at this; exact absurd i.isLt (by omega)
  have hex : ∃ m : ℕ, i.1 < clusterPrefix c (m + 1) :=
    ⟨K - 1, by rw [Nat.sub_add_cancel hK, clusterPrefix_K]; exact i.isLt⟩
  let m := Nat.find hex
  have hm_hi : i.1 < clusterPrefix c (m + 1) := Nat.find_spec hex
  have hm_lt : m < K := by
    have := Nat.find_min' hex (by rw [Nat.sub_add_cancel hK, clusterPrefix_K]; exact i.isLt)
    omega
  have hm_lo : clusterPrefix c m ≤ i.1 := by
    cases hm : m with
    | zero => simp
    | succ r => exact Nat.le_of_not_lt (Nat.find_min hex (by omega))
  refine ⟨⟨m, hm_lt⟩, ⟨hm_lo, hm_hi⟩, fun k hk ↦ Fin.ext ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne (show k.1 ≠ m from hne) with hlt | hgt
  · have := clusterPrefix_mono c (show k.1 + 1 ≤ m from hlt); omega
  · have := clusterPrefix_mono c (show m + 1 ≤ k.1 from hgt); omega

/-- Contiguous block assignment mapping each oscillator `i : Fin N` to its cluster index
`k : Fin K`, characterized by `clusterPrefix c k.1 ≤ i.1 < clusterPrefix c (k.1 + 1)`. -/
noncomputable def clusterAssign {N K : ℕ} (c : ClusterDist N K) (i : Fin N) : Fin K :=
  (existsUnique_clusterBlock c i).exists.choose

theorem clusterAssign_spec {N K : ℕ} (c : ClusterDist N K) (i : Fin N) :
    clusterPrefix c (clusterAssign c i).1 ≤ i.1 ∧
      i.1 < clusterPrefix c ((clusterAssign c i).1 + 1) :=
  (existsUnique_clusterBlock c i).exists.choose_spec

theorem clusterAssign_eq_iff {N K : ℕ} (c : ClusterDist N K) (i : Fin N) (k : Fin K) :
    clusterAssign c i = k ↔ clusterPrefix c k.1 ≤ i.1 ∧ i.1 < clusterPrefix c (k.1 + 1) :=
  ⟨fun h ↦ h ▸ clusterAssign_spec c i,
    fun h ↦ (existsUnique_clusterBlock c i).unique (clusterAssign_spec c i) h⟩

theorem clusterAssign_lt_iff {N K : ℕ} (c : ClusterDist N K) (i : Fin N) (m : ℕ) :
    (clusterAssign c i).1 < m ↔ i.1 < clusterPrefix c m := by
  have hs := clusterAssign_spec c i
  refine ⟨fun hlt ↦ hs.2.trans_le (clusterPrefix_mono c hlt), fun hlt ↦ ?_⟩
  by_contra hge; have := clusterPrefix_mono c (Nat.le_of_not_lt hge); omega

theorem clusterAssign_last {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (c : ClusterDist N K) :
    clusterAssign c ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by
  rw [clusterAssign_eq_iff]
  have hsucc : clusterPrefix c (K - 1 + 1) = N := by rw [Nat.sub_add_cancel hK, clusterPrefix_K]
  have hadd := clusterPrefix_succ c (Nat.sub_lt hK Nat.one_pos); rw [hsucc] at hadd
  have := c.pos ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  exact ⟨by dsimp; omega, by dsimp; rw [hsucc]; exact Nat.sub_lt hN Nat.one_pos⟩

theorem card_clusterAssign_eq {N K : ℕ} (c : ClusterDist N K) (k : Fin K) :
    (Finset.univ.filter (fun i : Fin N ↦ clusterAssign c i = k)).card = c.sizes k := by
  have hc := Finset.card_bij
    (s := Finset.univ.filter (fun i : Fin N ↦ clusterAssign c i = k))
    (t := Finset.Ico (clusterPrefix c k.1) (clusterPrefix c k.1 + c.sizes k))
    (i := fun x _ ↦ x.1)
    (fun x hx ↦ Finset.mem_Ico.mpr <| by
      simpa [clusterPrefix_succ c k.isLt] using
        (clusterAssign_eq_iff c x k).mp (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun m hm ↦ by
      rw [Finset.mem_Ico] at hm
      have hm_lt : m < N := by
        rw [← clusterPrefix_succ c k.isLt] at hm
        exact hm.2.trans_le ((clusterPrefix_mono c k.isLt).trans_eq (clusterPrefix_K c))
      exact ⟨⟨m, hm_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (clusterAssign_eq_iff c _ k).mpr (by rw [clusterPrefix_succ c k.isLt]; exact hm)⟩, rfl⟩)
  rw [hc, Nat.card_Ico]; omega

/-- Canonical representative oscillator `clusterPrefix c k.1` of cluster `k : Fin K`. -/
def clusterRep {N K : ℕ} (c : ClusterDist N K) (k : Fin K) : Fin N :=
  ⟨clusterPrefix c k.1, clusterPrefix_lt_N c k⟩

theorem clusterRep_val {N K : ℕ} (c : ClusterDist N K) (k : Fin K) :
    (clusterRep c k).1 = clusterPrefix c k.1 := by rfl

@[simp]
theorem clusterAssign_clusterRep {N K : ℕ} (c : ClusterDist N K) (k : Fin K) :
    clusterAssign c (clusterRep c k) = k := by
  rw [clusterAssign_eq_iff, clusterRep_val, clusterPrefix_succ c k.isLt]
  exact ⟨le_rfl, Nat.lt_add_of_pos_right (c.pos k)⟩

theorem clusterRep_injective {N K : ℕ} (c : ClusterDist N K) :
    Function.Injective (clusterRep c) := fun _ _ h ↦ by simpa using congrArg (clusterAssign c) h

theorem clusterRep_strictMono {N K : ℕ} (c : ClusterDist N K) :
    StrictMono (clusterRep c) := fun _ b hab ↦ clusterPrefix_lt_of_lt c hab b.isLt.le

theorem clusterRep_lt_N_sub_one_of_lt {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {k : Fin K} (hk : k.1 < K - 1) : (clusterRep c k).1 < N - 1 := by
  have := clusterPrefix_lt_of_lt c hk (Nat.sub_le K 1)
  have hadd := clusterPrefix_succ c (Nat.sub_lt hK Nat.one_pos)
  rw [Nat.sub_add_cancel hK, clusterPrefix_K] at hadd
  have := c.pos ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩; rw [clusterRep_val]; omega

/-- Embed a cluster vector `y : Fin K → ℝ` into `Fin N → ℝ` via `i ↦ y (clusterAssign c i)`. -/
noncomputable def clusterExpand {N K : ℕ} (c : ClusterDist N K) (y : Fin K → ℝ) : Fin N → ℝ :=
  fun i ↦ y (clusterAssign c i)

theorem clusterExpand_def {N K : ℕ} (c : ClusterDist N K) (y : Fin K → ℝ) :
    clusterExpand c y = fun i ↦ y (clusterAssign c i) := by rfl

@[simp]
theorem clusterExpand_apply {N K : ℕ} (c : ClusterDist N K) (y : Fin K → ℝ) (i : Fin N) :
    clusterExpand c y i = y (clusterAssign c i) := by rfl

theorem clusterExpand_clusterRep {N K : ℕ} (c : ClusterDist N K)
    (y : Fin K → ℝ) (k : Fin K) :
    clusterExpand c y (clusterRep c k) = y k := by
  rw [clusterExpand_apply, clusterAssign_clusterRep]

theorem clusterExpand_last {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (c : ClusterDist N K)
    (y : Fin K → ℝ) :
    clusterExpand c y ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
      y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by rw [clusterExpand_apply, clusterAssign_last hK hN]

theorem clusterExpand_sub {N K : ℕ} (c : ClusterDist N K) (y y' : Fin K → ℝ) :
    clusterExpand c y - clusterExpand c y' = clusterExpand c (y - y') := by
  ext i; simp [clusterExpand_apply]

theorem clusterExpand_zero {N K : ℕ} (c : ClusterDist N K) : clusterExpand c 0 = 0 := by
  ext i; simp [clusterExpand_apply]

theorem clusterExpand_nonneg {N K : ℕ} {c : ClusterDist N K} {y : Fin K → ℝ}
    (hy : ∀ k, 0 ≤ y k) : ∀ i, 0 ≤ clusterExpand c y i := fun i ↦ hy (clusterAssign c i)

theorem clusterExpand_mem_Icc {N K : ℕ} {c : ClusterDist N K} {y : Fin K → ℝ} {a b : ℝ}
    (hy : ∀ k, y k ∈ Icc a b) : ∀ i, clusterExpand c y i ∈ Icc a b :=
  fun i ↦ hy (clusterAssign c i)

theorem maxConc_clusterExpand {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) (y : Fin K → ℝ) :
    maxConc (c.N_pos hK) (clusterExpand c y) = maxConc hK y :=
  le_antisymm ((maxConc_le_iff _).mpr fun i ↦ by rw [clusterExpand_apply]; exact le_maxConc hK y _)
    ((maxConc_le_iff hK).mpr fun k ↦ by
      simpa [clusterExpand_clusterRep] using
        le_maxConc (c.N_pos hK) (clusterExpand c y) (clusterRep c k))

theorem sum_clusterExpand {N K : ℕ} (c : ClusterDist N K) (y : Fin K → ℝ) :
    ∑ i : Fin N, clusterExpand c y i = ∑ k : Fin K, (c.sizes k : ℝ) * y k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := clusterAssign c) (fun _ _ ↦ Finset.mem_univ _) (clusterExpand c y)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ clusterAssign c i = k),
      clusterExpand c y i =
      ∑ _i ∈ Finset.univ.filter (fun i : Fin N ↦ clusterAssign c i = k), y k :=
    Finset.sum_congr rfl fun i hi ↦ by rw [clusterExpand_apply, (Finset.mem_filter.mp hi).2]
  rw [hc, Finset.sum_const, nsmul_eq_mul, card_clusterAssign_eq c k]

theorem meanConc_clusterExpand {N K : ℕ} (c : ClusterDist N K) (y : Fin K → ℝ) :
    meanConc (clusterExpand c y) = (∑ k : Fin K, (c.sizes k : ℝ) * y k) / (N : ℝ) := by
  rw [meanConc_def, sum_clusterExpand]

theorem prefixSupNorm_clusterExpand_self {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {y : Fin K → ℝ} (hy : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0) :
    prefixSupNorm (N - 1) (Nat.sub_le N 1) (clusterExpand c y) =
      prefixSupNorm (K - 1) (Nat.sub_le K 1) y := by
  refine le_antisymm ?_ ?_
  · rw [prefixSupNorm_le_iff _ (prefixSupNorm_nonneg _ _ _)]; intro i
    rw [Fin.castLE_mk, clusterExpand_apply]
    by_cases hk : (clusterAssign c ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩).1 < K - 1
    · simpa [Fin.castLE] using abs_le_prefixSupNorm (Nat.sub_le K 1) y ⟨_, hk⟩
    · rw [show clusterAssign c ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩ =
          ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from Fin.ext (by dsimp; omega), hy, abs_zero]
      exact prefixSupNorm_nonneg _ _ _
  · rw [prefixSupNorm_le_iff _ (prefixSupNorm_nonneg _ _ _)]; intro k
    let kK : Fin K := ⟨k.1, lt_of_lt_of_le k.isLt (Nat.sub_le K 1)⟩
    have hk_lt := clusterRep_lt_N_sub_one_of_lt hK c (k := kK) k.isLt
    have ha := abs_le_prefixSupNorm (Nat.sub_le N 1) (clusterExpand c y) ⟨_, hk_lt⟩
    rwa [show Fin.castLE (Nat.sub_le N 1) ⟨_, hk_lt⟩ = clusterRep c kK from rfl,
      clusterExpand_clusterRep] at ha

theorem prefixSupNorm_clusterExpand_eq {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K)
    {y y' : Fin K → ℝ} (hy : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0)
    (hy' : y' ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0) :
    prefixSupNorm (N - 1) (Nat.sub_le N 1) (clusterExpand c y - clusterExpand c y') =
      prefixSupNorm (K - 1) (Nat.sub_le K 1) (y - y') := by
  rw [clusterExpand_sub]; exact prefixSupNorm_clusterExpand_self hK c (by simp [hy, hy'])

/-- `c'` smears cluster `K - 1` of `c` when `K < K'` and the first `K - 1` cluster sizes
(`k < K - 1` in 0-based indexing) agree identically. -/
def IsSmearing {N K K' : ℕ} (c : ClusterDist N K) (c' : ClusterDist N K') : Prop :=
  K < K' ∧ ∀ (k : Fin K) (hk' : (k : ℕ) < K'), (k : ℕ) < K - 1 → c'.sizes ⟨k.1, hk'⟩ = c.sizes k

theorem isSmearing_def {N K K' : ℕ} (c : ClusterDist N K) (c' : ClusterDist N K') :
    IsSmearing c c' ↔
      K < K' ∧ ∀ (k : Fin K) (hk' : (k : ℕ) < K'), (k : ℕ) < K - 1 →
        c'.sizes ⟨k.1, hk'⟩ = c.sizes k := by rfl

theorem IsSmearing.lt {N K K' : ℕ} {c : ClusterDist N K} {c' : ClusterDist N K'}
    (h : IsSmearing c c') : K < K' := by rw [isSmearing_def] at h; exact h.1

theorem IsSmearing.sizes_eq {N K K' : ℕ} {c : ClusterDist N K} {c' : ClusterDist N K'}
    (h : IsSmearing c c') {k : Fin K} (hk' : (k : ℕ) < K') (hk : (k : ℕ) < K - 1) :
    c'.sizes ⟨k.1, hk'⟩ = c.sizes k := by rw [isSmearing_def] at h; exact h.2 k hk' hk

theorem clusterPrefix_eq_of_isSmearing {N K K' : ℕ} {c : ClusterDist N K}
    {c' : ClusterDist N K'} (hsm : IsSmearing c c') {m : ℕ} (hm : m ≤ K - 1) :
    clusterPrefix c' m = clusterPrefix c m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hk : m < K := by omega
    rw [clusterPrefix_succ c' (hk.trans hsm.lt), clusterPrefix_succ c hk, ih (by omega),
      hsm.sizes_eq (k := ⟨m, hk⟩) (hk.trans hsm.lt) (show m < K - 1 by omega)]

theorem exists_smearing_iff {N K : ℕ} (hK : 0 < K) (c : ClusterDist N K) :
    (∃ (K' : ℕ) (c' : ClusterDist N K'), IsSmearing c c') ↔
      2 ≤ c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ := by
  constructor
  · rintro ⟨K', c', hsm⟩
    have hle : clusterPrefix c' (K + 1) ≤ N :=
      (clusterPrefix_mono c' hsm.lt).trans (clusterPrefix_K c').le
    have h1 := clusterPrefix_succ c' hsm.lt
    have h2 := clusterPrefix_succ c' (lt_trans (Nat.sub_lt hK Nat.one_pos) hsm.lt)
    rw [Nat.sub_add_cancel hK] at h2
    have h3 : clusterPrefix c' (K - 1) = clusterPrefix c (K - 1) :=
      clusterPrefix_eq_of_isSmearing hsm le_rfl
    have hc := clusterPrefix_succ c (Nat.sub_lt hK Nat.one_pos)
    rw [Nat.sub_add_cancel hK, clusterPrefix_K] at hc
    have := c'.pos ⟨K - 1, lt_trans (Nat.sub_lt hK Nat.one_pos) hsm.lt⟩
    have := c'.pos ⟨K, hsm.lt⟩; omega
  · intro h2
    let sizes' : Fin (K + 1) → ℕ := fun j ↦
      if hj : j.1 < K - 1 then c.sizes ⟨j.1, lt_of_lt_of_le hj (Nat.sub_le K 1)⟩
      else if j.1 = K - 1 then c.sizes ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ - 1 else 1
    have hpos' : ∀ j : Fin (K + 1), 0 < sizes' j := fun j ↦ by
      dsimp [sizes']; split_ifs <;> first | exact c.pos _ | exact Nat.one_pos | omega
    have hsum' : ∑ j : Fin (K + 1), sizes' j = N := by
      rw [Fin.sum_univ_castSucc]
      have hlast : sizes' (Fin.last K) = 1 := by
        have hlt : ¬ (Fin.last K).1 < K - 1 := by rw [Fin.val_last]; omega
        have hne : (Fin.last K).1 ≠ K - 1 := by rw [Fin.val_last]; omega
        dsimp [sizes']; split_ifs <;> first | exact absurd ‹_› hlt | exact absurd ‹_› hne | rfl
      have hadd : ∑ j : Fin K, (sizes' j.castSucc + if j.1 = K - 1 then 1 else 0) =
          ∑ j : Fin K, c.sizes j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h1 : j.1 < K - 1
        · simp [sizes', h1, show j.1 ≠ K - 1 by omega]
        · by_cases h2' : j.1 = K - 1
          · have hkj : (⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ : Fin K) = j := Fin.ext h2'.symm
            have hp := c.pos j; simp [sizes', ← hkj]; omega
          · omega
      have hone : ∑ j : Fin K, (if j.1 = K - 1 then 1 else 0) = 1 := by
        rw [show (fun j : Fin K ↦ if j.1 = K - 1 then 1 else 0) =
          fun j ↦ if j = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ then 1 else 0 from
          funext fun j ↦ by simp [Fin.ext_iff]]
        simp
      rw [Finset.sum_add_distrib, hone, c.sum_eq] at hadd; linarith
    exact ⟨K + 1, ⟨sizes', hpos', hsum'⟩, Nat.lt_succ_self K,
      fun k _ hk ↦ by dsimp [sizes']; simp [hk]⟩

theorem clusterAssign_eq_of_isSmearing_lt {N K K' : ℕ} {c : ClusterDist N K}
    {c' : ClusterDist N K'} (hsm : IsSmearing c c') {i : Fin N}
    (hi : (clusterAssign c i).1 < K - 1) :
    clusterAssign c' i = ⟨(clusterAssign c i).1, (clusterAssign c i).isLt.trans hsm.lt⟩ := by
  rw [clusterAssign_eq_iff, clusterPrefix_eq_of_isSmearing hsm hi.le,
    clusterPrefix_eq_of_isSmearing hsm (Nat.succ_le_of_lt hi)]
  exact clusterAssign_spec c i

theorem clusterAssign_ge_of_isSmearing_ge {N K K' : ℕ} {c : ClusterDist N K}
    {c' : ClusterDist N K'} (hsm : IsSmearing c c') {i : Fin N}
    (hi : K - 1 ≤ (clusterAssign c i).1) : K - 1 ≤ (clusterAssign c' i).1 := by
  have h1 : ¬ i.1 < clusterPrefix c (K - 1) := by rw [← clusterAssign_lt_iff c i (K - 1)]; omega
  have h2 : ¬ i.1 < clusterPrefix c' (K - 1) := by rwa [clusterPrefix_eq_of_isSmearing hsm le_rfl]
  rw [← clusterAssign_lt_iff c' i (K - 1)] at h2; omega

theorem prefixSupNorm_clusterExpand_sub_of_isSmearing {N K K' : ℕ} (hK : 0 < K)
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    {y' : Fin K' → ℝ} {y : Fin K → ℝ}
    (hy' : y' ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0)
    (hy : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0) :
    prefixSupNorm (N - 1) (Nat.sub_le N 1) (clusterExpand c' y' - clusterExpand c y) =
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            (fun k : Fin K ↦ y' ⟨k.1, k.isLt.trans hsm.lt⟩ - y k))
          (Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
            (fun j : Fin (K' - K) ↦ |y' ⟨K - 1 + j.1, by omega⟩|)) := by
  have hK' : 0 < K' := hK.trans hsm.lt
  have hrhs_nn : 0 ≤ max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
      (fun k : Fin K ↦ y' ⟨k.1, k.isLt.trans hsm.lt⟩ - y k))
      (Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
        (fun j : Fin (K' - K) ↦ |y' ⟨K - 1 + j.1, by omega⟩|)) :=
    le_max_of_le_left (prefixSupNorm_nonneg _ _ _)
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [prefixSupNorm_le_iff _ hrhs_nn]; intro i
    rw [Fin.castLE_mk, Pi.sub_apply, clusterExpand_apply, clusterExpand_apply]
    let iN : Fin N := ⟨i.1, lt_of_lt_of_le i.isLt (Nat.sub_le N 1)⟩
    by_cases hi : (clusterAssign c iN).1 < K - 1
    · rw [clusterAssign_eq_of_isSmearing_lt hsm hi]
      exact (abs_le_prefixSupNorm (Nat.sub_le K 1)
        (fun k : Fin K ↦ y' ⟨k.1, k.isLt.trans hsm.lt⟩ - y k)
        ⟨(clusterAssign c iN).1, hi⟩).trans (le_max_left _ _)
    · have hge := clusterAssign_ge_of_isSmearing_ge hsm (Nat.le_of_not_lt hi)
      rw [show clusterAssign c iN = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ from
        Fin.ext (by dsimp; omega), hy, sub_zero]
      by_cases hk' : (clusterAssign c' iN).1 < K' - 1
      · let j : Fin (K' - K) := ⟨(clusterAssign c' iN).1 - (K - 1), by omega⟩
        have hle := Finset.le_sup' (f := fun j : Fin (K' - K) ↦
          |y' ⟨K - 1 + j.1, by omega⟩|) (Finset.mem_univ j)
        rw [show (⟨K - 1 + j.1, by omega⟩ : Fin K') = clusterAssign c' iN from
          Fin.ext (by dsimp [j]; omega)] at hle
        exact hle.trans (le_max_right _ _)
      · rw [show clusterAssign c' iN = ⟨K' - 1, Nat.sub_lt hK' Nat.one_pos⟩ from
          Fin.ext (by dsimp; omega), hy', abs_zero]; exact hrhs_nn
  · rw [prefixSupNorm_le_iff _ (prefixSupNorm_nonneg _ _ _)]; intro k
    let kK : Fin K := ⟨k.1, lt_of_lt_of_le k.isLt (Nat.sub_le K 1)⟩
    have hrep_lt := clusterRep_lt_N_sub_one_of_lt hK c (k := kK) k.isLt
    have ha := abs_le_prefixSupNorm (Nat.sub_le N 1)
      (clusterExpand c' y' - clusterExpand c y) ⟨_, hrep_lt⟩
    have hsm_rep := clusterAssign_eq_of_isSmearing_lt hsm (i := clusterRep c kK)
      (by rw [clusterAssign_clusterRep]; exact k.isLt)
    rw [clusterAssign_clusterRep] at hsm_rep
    rwa [show Fin.castLE (Nat.sub_le N 1) ⟨_, hrep_lt⟩ = clusterRep c kK from rfl,
      Pi.sub_apply, clusterExpand_clusterRep, clusterExpand_apply, hsm_rep] at ha
  · refine Finset.sup'_le _ _ fun j _ ↦ ?_
    let k' : Fin K' := ⟨K - 1 + j.1, by omega⟩
    have hrep_lt := clusterRep_lt_N_sub_one_of_lt hK' c' (k := k') (by dsimp [k']; omega)
    have ha := abs_le_prefixSupNorm (Nat.sub_le N 1)
      (clusterExpand c' y' - clusterExpand c y) ⟨_, hrep_lt⟩
    have hnot : ¬ (clusterRep c' k').1 < clusterPrefix c (K - 1) := by
      rw [clusterRep_val, ← clusterPrefix_eq_of_isSmearing hsm le_rfl]
      exact not_lt.mpr (clusterPrefix_mono c' (by dsimp [k']; omega))
    rw [← clusterAssign_lt_iff c _ (K - 1)] at hnot
    have hc_eq : clusterAssign c (clusterRep c' k') = ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ :=
      Fin.ext (by dsimp; omega)
    rwa [show Fin.castLE (Nat.sub_le N 1) ⟨_, hrep_lt⟩ = clusterRep c' k' from rfl,
      Pi.sub_apply, clusterExpand_clusterRep, clusterExpand_apply, hc_eq, hy, sub_zero] at ha

theorem prefixSupNorm_clusterExpand_sub_of_isSmearing_nonneg {N K K' : ℕ} (hK : 0 < K)
    {c : ClusterDist N K} {c' : ClusterDist N K'} (hsm : IsSmearing c c')
    {y' : Fin K' → ℝ} {y : Fin K → ℝ} (hy'_nn : ∀ k, 0 ≤ y' k)
    (hy' : y' ⟨K' - 1, Nat.sub_lt (hK.trans hsm.lt) Nat.one_pos⟩ = 0)
    (hy : y ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = 0) :
    prefixSupNorm (N - 1) (Nat.sub_le N 1) (clusterExpand c' y' - clusterExpand c y) =
      max (prefixSupNorm (K - 1) (Nat.sub_le K 1)
            (fun k : Fin K ↦ y' ⟨k.1, k.isLt.trans hsm.lt⟩ - y k))
          (Finset.univ.sup' ⟨⟨0, Nat.sub_pos_of_lt hsm.lt⟩, Finset.mem_univ _⟩
            (fun j : Fin (K' - K) ↦ y' ⟨K - 1 + j.1, by omega⟩)) := by
  rw [prefixSupNorm_clusterExpand_sub_of_isSmearing hK hsm hy' hy]
  congr 2; ext j; exact abs_of_nonneg (hy'_nn _)

/-- Uniformly scaled cluster distribution `{q n_k}_{k=1}^K` of total population `q * N`. -/
def clusterScale {N K : ℕ} (c : ClusterDist N K) (q : ℕ) (hq : 0 < q) :
    ClusterDist (q * N) K where
  sizes k := q * c.sizes k
  pos k := Nat.mul_pos hq (c.pos k)
  sum_eq := by rw [← Finset.mul_sum, c.sum_eq]

@[simp]
theorem clusterScale_sizes {N K : ℕ} (c : ClusterDist N K) (q : ℕ) (hq : 0 < q) (k : Fin K) :
    (clusterScale c q hq).sizes k = q * c.sizes k := by rfl

theorem clusterPrefix_clusterScale {N K : ℕ} (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    (k : ℕ) : clusterPrefix (clusterScale c q hq) k = q * clusterPrefix c k := by
  rw [clusterPrefix_def, clusterPrefix_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp

theorem clusterAssign_clusterScale {N K : ℕ} (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    (j : Fin (q * N)) :
    clusterAssign (clusterScale c q hq) j =
      clusterAssign c ⟨j.1 / q, (Nat.div_lt_iff_lt_mul hq).mpr (mul_comm q N ▸ j.isLt)⟩ := by
  rw [clusterAssign_eq_iff, clusterPrefix_clusterScale, clusterPrefix_clusterScale]
  have hs := clusterAssign_spec c ⟨j.1 / q, (Nat.div_lt_iff_lt_mul hq).mpr (mul_comm q N ▸ j.isLt)⟩
  dsimp at hs
  exact ⟨mul_comm q (clusterPrefix c _) ▸ (Nat.le_div_iff_mul_le hq).mp hs.1,
    mul_comm q (clusterPrefix c _) ▸ (Nat.div_lt_iff_lt_mul hq).mp hs.2⟩

theorem clusterRep_clusterScale_val {N K : ℕ} (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    (k : Fin K) : (clusterRep (clusterScale c q hq) k).1 = q * (clusterRep c k).1 := by
  rw [clusterRep_val, clusterRep_val, clusterPrefix_clusterScale]

theorem clusterExpand_clusterScale {N K : ℕ} (c : ClusterDist N K) (q : ℕ) (hq : 0 < q)
    (y : Fin K → ℝ) (j : Fin (q * N)) :
    clusterExpand (clusterScale c q hq) y j =
      clusterExpand c y ⟨j.1 / q, (Nat.div_lt_iff_lt_mul hq).mpr (mul_comm q N ▸ j.isLt)⟩ := by
  rw [clusterExpand_apply, clusterExpand_apply, clusterAssign_clusterScale]

theorem meanConc_clusterExpand_clusterScale {N K : ℕ} (c : ClusterDist N K) (q : ℕ)
    (hq : 0 < q) (y : Fin K → ℝ) :
    meanConc (clusterExpand (clusterScale c q hq) y) = meanConc (clusterExpand c y) := by
  rw [meanConc_clusterExpand, meanConc_clusterExpand]
  have hsum : ∑ k : Fin K, ((clusterScale c q hq).sizes k : ℝ) * y k =
      (q : ℝ) * ∑ k : Fin K, (c.sizes k : ℝ) * y k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]
  rw [hsum, Nat.cast_mul, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hq.ne')]

end Papers.arxiv_2405_07752
