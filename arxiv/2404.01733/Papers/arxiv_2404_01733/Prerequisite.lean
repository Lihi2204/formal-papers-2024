module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Borodulin-Nadzieja, Barnabás Farkas,
   Sebastian Jachimek, Anna Pelczar-Barwacz, "The zoo of combinatorial Banach spaces",
   arXiv:2404.01733, https://arxiv.org/abs/2404.01733, DOI:
   https://doi.org/10.4064/sm240407-14-1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01733.Structural

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.PSeries

/-!
# Section 4.F (Part 1): Prerequisite Subspaces & Theorem 4.13 (`ZOO-fin.tex:677–718`)

Given a Banach space $Y$ with a normalized $1$-unconditional Schauder basis $(b_m)_{m \in
\mathbb{N}}$, we partition $\mathbb{N}$ into dyadic blocks $B_m = [2^{m+2} - 4, 2^{m+3} - 4)$ of
size $2^{m+2}$ (matching $I_{m+3} = [2^{m+2}, 2^{m+3})$ on $\Omega = \bigcup_{n \ge 3} I_n$ via the
shift $k \mapsto k + 4$) and define
$$\mathcal{F}(Y) = \left\{F \in [\mathbb{N}]^{<\infty} : \exists \sigma \in B_{Y^*},\;
  \forall m \in \mathbb{N},\; \sigma(b_m) = \frac{|F \cap B_m|}{2^{m+2}}\right\}.$$

## Main declarations

- `Papers.arxiv_2404_01733.prereqBlock`, `Papers.arxiv_2404_01733.prereqBlockIdx`:
  shifted dyadic blocks $B_m$ of size $2^{m+2}$ partitioning $\mathbb{N}$.
- `Papers.arxiv_2404_01733.IsOneUnconditional`: $1$-unconditionality on finite basis combinations.
- `Papers.arxiv_2404_01733.prereqFamily`, `Papers.arxiv_2404_01733.isFHC_prereqFamily`:
  the prerequisite family $\mathcal{F}(Y) \in \mathrm{FHC}$.
- `Papers.arxiv_2404_01733.prereqAvgVec`, `Papers.arxiv_2404_01733.prereqEmbedCLM`,
  `Papers.arxiv_2404_01733.prereqAvgProjCLM`, `Papers.arxiv_2404_01733.prereqRetractCLM`,
  `Papers.arxiv_2404_01733.isComplementedSubspaceIso_prereqFamily`:
  **Theorem 4.13** — normalized block sequence $x_m = \chi_{B_m} / |B_m|$ in
  $X_{\mathcal{F}(Y)}$ $2$-equivalent to $(b_m)$, norm-$1$ block-averaging projection $T$, and
  complemented subspace isomorphism $Y \hookrightarrow_c X_{\mathcal{F}(Y)}$.

## Source correspondence

- `ZOO-fin.tex`, lines 677–718 (`arXiv:2404.01733`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01733

open Filter Function Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### 1. Dyadic Prerequisite Partition $(B_m)_{m \in \mathbb{N}}$ and Subset-Average Lemma -/

section PrereqBlocks

/-- Shifted dyadic block $B_m = [2^{m+2} - 4, 2^{m+3} - 4)$ of cardinality $2^{m+2}$, matching
$I_{m+3} = [2^{m+2}, 2^{m+3})$ in `ZOO-fin.tex:680` under $k \mapsto k + 4$. -/
def prereqBlock (m : ℕ) : Finset ℕ :=
  Finset.Ico (2 ^ (m + 2) - 4) (2 ^ (m + 3) - 4)

theorem prereqBlock_def (m : ℕ) :
    prereqBlock m = Finset.Ico (2 ^ (m + 2) - 4) (2 ^ (m + 3) - 4) := by rfl

/-- Unique block index $m$ with $k \in B_m$, given by $\lfloor \log_2(k + 4) \rfloor - 2$. -/
def prereqBlockIdx (k : ℕ) : ℕ :=
  Nat.log 2 (k + 4) - 2

theorem four_le_two_pow_add_two (m : ℕ) : 4 ≤ 2 ^ (m + 2) := by
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

@[simp]
theorem mem_prereqBlock_iff {m k : ℕ} :
    k ∈ prereqBlock m ↔ 2 ^ (m + 2) ≤ k + 4 ∧ k + 4 < 2 ^ (m + 3) := by
  have h1 : 4 ≤ 2 ^ (m + 2) := four_le_two_pow_add_two m
  have h2 : 4 ≤ 2 ^ (m + 3) := four_le_two_pow_add_two (m + 1)
  rw [prereqBlock_def, Finset.mem_Ico]
  omega

@[simp]
theorem card_prereqBlock (m : ℕ) : (prereqBlock m).card = 2 ^ (m + 2) := by
  have h1 : 4 ≤ 2 ^ (m + 2) := four_le_two_pow_add_two m
  have h2 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by ring
  rw [prereqBlock_def, Nat.card_Ico]
  omega

theorem prereqBlock_nonempty (m : ℕ) : (prereqBlock m).Nonempty := by
  refine Finset.card_pos.mp ?_
  rw [card_prereqBlock]
  positivity

theorem mem_prereqBlock_prereqBlockIdx (k : ℕ) : k ∈ prereqBlock (prereqBlockIdx k) := by
  have hge2 : 2 ≤ Nat.log 2 (k + 4) := by
    calc 2 = Nat.log 2 4 := by decide
      _ ≤ Nat.log 2 (k + 4) := Nat.log_mono_right (by omega)
  have hlo : 2 ^ Nat.log 2 (k + 4) ≤ k + 4 := Nat.pow_log_le_self 2 (by omega)
  have hhi : k + 4 < 2 ^ (Nat.log 2 (k + 4) + 1) := Nat.lt_pow_succ_log_self (by omega) (k + 4)
  rw [mem_prereqBlock_iff, prereqBlockIdx]
  have heq1 : Nat.log 2 (k + 4) - 2 + 2 = Nat.log 2 (k + 4) := by omega
  have heq2 : Nat.log 2 (k + 4) - 2 + 3 = Nat.log 2 (k + 4) + 1 := by omega
  rw [heq1, heq2]
  exact ⟨hlo, hhi⟩

theorem pairwise_disjoint_prereqBlock :
    Pairwise (Disjoint on fun m : ℕ ↦ (prereqBlock m : Set ℕ)) := by
  intro m₁ m₂ hne
  rw [Function.onFun, Set.disjoint_left]
  intro k hk₁ hk₂
  rw [Finset.mem_coe, mem_prereqBlock_iff] at hk₁ hk₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : 2 ^ (m₁ + 3) ≤ 2 ^ (m₂ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  · have hle : 2 ^ (m₂ + 3) ≤ 2 ^ (m₁ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem prereqBlockIdx_eq_of_mem {m k : ℕ} (hk : k ∈ prereqBlock m) :
    prereqBlockIdx k = m := by
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_prereqBlock (Ne.symm hne)) hk
    (mem_prereqBlock_prereqBlockIdx k)

theorem mem_prereqBlock_iff_prereqBlockIdx_eq {m k : ℕ} :
    k ∈ prereqBlock m ↔ prereqBlockIdx k = m :=
  ⟨prereqBlockIdx_eq_of_mem, fun h ↦ h ▸ mem_prereqBlock_prereqBlockIdx k⟩

theorem iUnion_prereqBlock : (⋃ m : ℕ, (prereqBlock m : Set ℕ)) = univ :=
  eq_univ_of_forall fun k ↦ mem_iUnion.mpr ⟨prereqBlockIdx k, mem_prereqBlock_prereqBlockIdx k⟩

/-- Double-counting subset-average inequality via `Finset.powersetCard`: for any finite set `B`
and `r ≤ B.card`, some `r`-element subset `E ⊆ B` has average at least that of `B`. -/
theorem exists_powersetCard_sum_ge {α : Type*} (B : Finset α) {r : ℕ}
    (hr : r ≤ B.card) (f : α → ℝ) :
    ∃ E ⊆ B, E.card = r ∧ (r : ℝ) * ∑ i ∈ B, f i ≤ (B.card : ℝ) * ∑ i ∈ E, f i := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · exact ⟨∅, Finset.empty_subset B, rfl, by simp⟩
  · have hP_ne : (B.powersetCard r).Nonempty := by
      obtain ⟨E, hEB, hEc⟩ := B.exists_subset_card_eq hr
      exact ⟨E, Finset.mem_powersetCard.mpr ⟨hEB, hEc⟩⟩
    obtain ⟨E, hEP, hEmax⟩ := (B.powersetCard r).exists_max_image (fun S ↦ ∑ i ∈ S, f i) hP_ne
    obtain ⟨hEB, hEc⟩ := Finset.mem_powersetCard.mp hEP
    refine ⟨E, hEB, hEc, ?_⟩
    have hcount (i : α) (hi : i ∈ B) :
        ((B.powersetCard r).filter (i ∈ ·)).card = (B.card - 1).choose (r - 1) := by
      have hbij : ((B.powersetCard r).filter (i ∈ ·)).card =
          ((B.erase i).powersetCard (r - 1)).card := by
        refine Finset.card_bij (fun S _ ↦ S.erase i) ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSP, hiS⟩
          rcases Finset.mem_powersetCard.mp hSP with ⟨hSB, hSc⟩
          refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by
            rw [Finset.card_erase_of_mem hiS, hSc]⟩
          rcases Finset.mem_erase.mp hx with ⟨hxi, hxS⟩
          exact Finset.mem_erase.mpr ⟨hxi, hSB hxS⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have hi₁ : i ∈ S₁ := (Finset.mem_filter.mp hS₁).2
          have hi₂ : i ∈ S₂ := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.insert_erase hi₁, ← Finset.insert_erase hi₂, heq]
        · intro T hT
          rcases Finset.mem_powersetCard.mp hT with ⟨hTB, hTc⟩
          have hiT : i ∉ T := fun h ↦ (Finset.mem_erase.mp (hTB h)).1 rfl
          refine ⟨insert i T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
            Finset.mem_insert_self i T⟩, Finset.erase_insert hiT⟩
          · intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxT
            · exact hi
            · exact Finset.mem_of_mem_erase (hTB hxT)
          · rw [Finset.card_insert_of_notMem hiT, hTc]
            omega
      rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hi]
    have hswap : ∑ S ∈ B.powersetCard r, ∑ i ∈ S, f i =
        ((B.card - 1).choose (r - 1) : ℝ) * ∑ i ∈ B, f i := by
      calc ∑ S ∈ B.powersetCard r, ∑ i ∈ S, f i
          = ∑ S ∈ B.powersetCard r, ∑ i ∈ B, if i ∈ S then f i else 0 := by
            refine Finset.sum_congr rfl fun S hS ↦ ?_
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (Finset.mem_powersetCard.mp hS).1]
        _ = ∑ i ∈ B, ∑ S ∈ B.powersetCard r, if i ∈ S then f i else 0 := Finset.sum_comm
        _ = ∑ i ∈ B, ((B.card - 1).choose (r - 1) : ℝ) * f i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, hcount i hi, nsmul_eq_mul]
        _ = ((B.card - 1).choose (r - 1) : ℝ) * ∑ i ∈ B, f i := (Finset.mul_sum ..).symm
    have hbinom_nat : B.card * (B.card - 1).choose (r - 1) = r * B.card.choose r := by
      have hB_pos : 1 ≤ B.card := hr_pos.trans_le hr
      have h1 := Nat.add_one_mul_choose_eq (B.card - 1) (r - 1)
      have hb : B.card - 1 + 1 = B.card := by omega
      have hr' : r - 1 + 1 = r := by omega
      rw [hb, hr'] at h1
      linarith
    have hP_card_pos : (0 : ℝ) < (B.card.choose r : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hr)
    have hsum_le : ∑ S ∈ B.powersetCard r, ∑ i ∈ S, f i ≤
        (B.card.choose r : ℝ) * ∑ i ∈ E, f i := by
      calc ∑ S ∈ B.powersetCard r, ∑ i ∈ S, f i
          ≤ ∑ _S ∈ B.powersetCard r, ∑ i ∈ E, f i := Finset.sum_le_sum fun S hS ↦ hEmax S hS
        _ = (B.card.choose r : ℝ) * ∑ i ∈ E, f i := by
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    have hmul_le : (B.card.choose r : ℝ) * ((r : ℝ) * ∑ i ∈ B, f i) ≤
        (B.card.choose r : ℝ) * ((B.card : ℝ) * ∑ i ∈ E, f i) := by
      have hbinom : (B.card : ℝ) * ((B.card - 1).choose (r - 1) : ℝ) =
          (r : ℝ) * (B.card.choose r : ℝ) := by exact_mod_cast hbinom_nat
      calc (B.card.choose r : ℝ) * ((r : ℝ) * ∑ i ∈ B, f i)
          = ((r : ℝ) * (B.card.choose r : ℝ)) * ∑ i ∈ B, f i := by ring
        _ = (B.card : ℝ) * (((B.card - 1).choose (r - 1) : ℝ) * ∑ i ∈ B, f i) := by
            rw [← hbinom]; ring
        _ = (B.card : ℝ) * ∑ S ∈ B.powersetCard r, ∑ i ∈ S, f i := by rw [hswap]
        _ ≤ (B.card : ℝ) * ((B.card.choose r : ℝ) * ∑ i ∈ E, f i) :=
            mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg _)
        _ = (B.card.choose r : ℝ) * ((B.card : ℝ) * ∑ i ∈ E, f i) := by ring
    exact le_of_mul_le_mul_left hmul_le hP_card_pos

/-- Sum of $1 / 2^{m+2}$ over any finite set of block indices is at most $1/2$. -/
theorem sum_inv_two_pow_add_two_le_half (A : Finset ℕ) :
    ∑ m ∈ A, (1 : ℝ) / (2 ^ (m + 2) : ℝ) ≤ 1 / 2 := by
  have heq (m : ℕ) : (1 : ℝ) / (2 ^ (m + 2) : ℝ) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := by
    rw [one_div_pow]
    ring
  have hsum : Summable (fun m : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 4 : ℝ)
  calc ∑ m ∈ A, (1 : ℝ) / (2 ^ (m + 2) : ℝ)
      = ∑ m ∈ A, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m := Finset.sum_congr rfl fun m _ ↦ heq m
    _ ≤ ∑' m : ℕ, (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ m :=
        hsum.sum_le_tsum A fun _ _ ↦ by positivity
    _ = (1 / 4 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 / 2 := by norm_num

end PrereqBlocks

/-! ### 2. $1$-Unconditional Bases and the Prerequisite Family $\mathcal{F}(Y)$ -/

section PrereqFamilyDef

/-- An unconditional Schauder basis `b` is **$1$-unconditional** if finite basis combinations have
monotone norm with respect to coordinatewise absolute values (`ZOO-fin.tex:680`). -/
def IsOneUnconditional {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ι ℝ X) : Prop :=
  ∀ (s : Finset ι) (a c : ι → ℝ), (∀ m ∈ s, |a m| ≤ |c m|) →
    ‖∑ m ∈ s, a m • b m‖ ≤ ‖∑ m ∈ s, c m • b m‖

theorem isOneUnconditional_def {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (b : UnconditionalSchauderBasis ι ℝ X) :
    IsOneUnconditional b =
      (∀ (s : Finset ι) (a c : ι → ℝ), (∀ m ∈ s, |a m| ≤ |c m|) →
        ‖∑ m ∈ s, a m • b m‖ ≤ ‖∑ m ∈ s, c m • b m‖) := by rfl

section OneUncondLemmas

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {b : UnconditionalSchauderBasis ℕ ℝ Y}

/-- Biorthogonality $b_i^*(b_j) = \delta_{i, j}$ for an unconditional Schauder basis. -/
theorem uncondBasis_coord_apply (b : UnconditionalSchauderBasis ℕ ℝ Y) (i j : ℕ) :
    b.coord i (b j) = if i = j then 1 else 0 := by
  let s : Finset ℕ := {i, j}
  have his : i ∈ s := Finset.mem_insert_self i {j}
  have hjs : j ∈ s := Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self j))
  have hsum : ∑ k ∈ s, (if k = j then (1 : ℝ) else 0) • b k = b j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hnot; exact absurd hjs hnot
  rw [← hsum]
  exact GeneralSchauderBasis.coord_sum b (fun k ↦ if k = j then (1 : ℝ) else 0) his

theorem tendsto_proj_range_uncond (b : UnconditionalSchauderBasis ℕ ℝ Y) (y : Y) :
    Tendsto (fun N : ℕ ↦ b.proj (Finset.range N) y) atTop (𝓝 y) := by
  have h := b.toSchauderBasis.tendsto_proj y
  exact h.congr fun N ↦ by rw [b.toSchauderBasis_proj N]

/-- Under $1$-unconditionality, every finite combination $\sum_{m \in s} c_m b_m$ with
$|c_m| \le |b^*_m(y)|$ has norm at most $\|y\|$. -/
theorem IsOneUnconditional.norm_sum_le_of_le_coord (hb_one : IsOneUnconditional b)
    (s : Finset ℕ) (c : ℕ → ℝ) (y : Y) (hc : ∀ m ∈ s, |c m| ≤ |b.coord m y|) :
    ‖∑ m ∈ s, c m • b m‖ ≤ ‖y‖ := by
  have hproj_tendsto : Tendsto (fun N : ℕ ↦ ‖b.proj (Finset.range N) y‖) atTop (𝓝 ‖y‖) :=
    (tendsto_proj_range_uncond b y).norm
  let N₀ : ℕ := s.sup id + 1
  refine ge_of_tendsto hproj_tendsto (Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
  have hsN : s ⊆ Finset.range N := fun m hm ↦ by
    have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm
    exact Finset.mem_range.mpr (by omega)
  have hsub : ∑ m ∈ s, c m • b m = ∑ m ∈ Finset.range N, (if m ∈ s then c m else 0) • b m := by
    calc ∑ m ∈ s, c m • b m
        = ∑ m ∈ (Finset.range N).filter (· ∈ s), c m • b m := by
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsN]
      _ = ∑ m ∈ Finset.range N, (if m ∈ s then c m else 0) • b m := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
  rw [hsub]
  refine (hb_one (Finset.range N) (fun m ↦ if m ∈ s then c m else 0)
    (fun m ↦ b.coord m y) fun m _ ↦ ?_).trans_eq ?_
  · split_ifs with hm
    · exact hc m hm
    · simp
  · rw [GeneralSchauderBasis.proj_apply]

theorem IsOneUnconditional.norm_coord_le_one (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) (m : ℕ) : ‖b.coord m‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  have hbm : ‖b m‖ = 1 := GeneralSchauderBasis.isNormalized_iff.mp hb_norm m
  calc ‖b.coord m y‖ = ‖b.coord m y • b m‖ := by rw [norm_smul, hbm, mul_one]
    _ = ‖∑ i ∈ ({m} : Finset ℕ), b.coord i y • b i‖ := by simp
    _ ≤ ‖y‖ := hb_one.norm_sum_le_of_le_coord {m} (fun i ↦ b.coord i y) y fun _ _ ↦ le_rfl
    _ = 1 * ‖y‖ := (one_mul _).symm

/-- **1-unconditional dual lattice lemma**: if $\sigma \in Y^*$ and $w : \mathbb{N} \to \mathbb{R}$
is supported on a finite set $S$ with $|w(m)| \le |\sigma(b_m)|$, then
$\tau = \sum_{m \in S} w(m) b_m^* \in Y^*$ satisfies $\tau(b_m) = w(m)$ for all $m$ and
$\|\tau\|_{Y^*} \le \|\sigma\|_{Y^*}$. -/
theorem IsOneUnconditional.exists_dual_of_abs_le (hb_one : IsOneUnconditional b)
    (σ : StrongDual ℝ Y) (S : Finset ℕ) (w : ℕ → ℝ)
    (hw_supp : ∀ m ∉ S, w m = 0) (hw_le : ∀ m ∈ S, |w m| ≤ |σ (b m)|) :
    ∃ τ : StrongDual ℝ Y, ‖τ‖ ≤ ‖σ‖ ∧ ∀ m : ℕ, τ (b m) = w m := by
  let τ : StrongDual ℝ Y := ∑ m ∈ S, w m • b.coord m
  refine ⟨τ, ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg σ) fun y ↦ ?_, fun m ↦ ?_⟩
  · let c : ℕ → ℝ := fun m ↦ if σ (b m) = 0 then 0 else (w m / σ (b m)) * b.coord m y
    have hterm (m : ℕ) (hm : m ∈ S) : w m * b.coord m y = c m * σ (b m) := by
      dsimp only [c]
      split_ifs with h0
      · have hw0 : w m = 0 := abs_nonpos_iff.mp ((hw_le m hm).trans (by simp [h0]))
        simp [hw0]
      · calc w m * b.coord m y = (w m / σ (b m)) * σ (b m) * b.coord m y := by
              rw [div_mul_cancel₀ _ h0]
          _ = (w m / σ (b m)) * b.coord m y * σ (b m) := by ring
    have hc_le (m : ℕ) (hm : m ∈ S) : |c m| ≤ |b.coord m y| := by
      dsimp only [c]
      split_ifs with h0
      · simp
      · rw [abs_mul, abs_div]
        have hdiv : |w m| / |σ (b m)| ≤ 1 := (div_le_one (abs_pos.mpr h0)).mpr (hw_le m hm)
        calc (|w m| / |σ (b m)|) * |b.coord m y| ≤ 1 * |b.coord m y| :=
              mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
          _ = |b.coord m y| := one_mul _
    let z : Y := ∑ m ∈ S, c m • b m
    have hτy : τ y = σ z := by
      dsimp only [τ, z]
      rw [FunLike.coe_sum, Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_smul]
      exact hterm m hm
    calc ‖τ y‖ = ‖σ z‖ := by rw [hτy]
      _ ≤ ‖σ‖ * ‖z‖ := σ.le_opNorm z
      _ ≤ ‖σ‖ * ‖y‖ := mul_le_mul_of_nonneg_left
          (hb_one.norm_sum_le_of_le_coord S c y hc_le) (norm_nonneg σ)
  · dsimp only [τ]
    rw [FunLike.coe_sum, Finset.sum_apply]
    by_cases hm : m ∈ S
    · rw [Finset.sum_eq_single m]
      · simp [uncondBasis_coord_apply]
      · intro j _ hjm
        simp [uncondBasis_coord_apply, hjm]
      · intro hnot; exact absurd hm hnot
    · rw [Finset.sum_eq_zero fun j hj ↦ ?_, hw_supp m hm]
      have hjm : j ≠ m := fun h ↦ hm (h ▸ hj)
      simp [uncondBasis_coord_apply, hjm]

end OneUncondLemmas

/-- **Prerequisite family $\mathcal{F}(Y)$ (`ZOO-fin.tex:681`)** associated to an unconditional
Schauder basis `b` of a Banach space `Y`: finite subsets $F \subseteq \mathbb{N}$ whose dyadic block
densities $(|F \cap B_m| / 2^{m+2})_{m \in \mathbb{N}}$ represent a functional in $B_{Y^*}$. -/
def prereqFamily {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : UnconditionalSchauderBasis ℕ ℝ Y) : Set (Set ℕ) :=
  {F ∈ finiteSubsets ℕ | ∃ σ : StrongDual ℝ Y, ‖σ‖ ≤ 1 ∧
    ∀ m : ℕ, σ (b m) = ((F ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)}

theorem prereqFamily_def {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : UnconditionalSchauderBasis ℕ ℝ Y) :
    prereqFamily b = {F ∈ finiteSubsets ℕ | ∃ σ : StrongDual ℝ Y, ‖σ‖ ≤ 1 ∧
      ∀ m : ℕ, σ (b m) = ((F ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)} := by rfl

theorem mem_prereqFamily_iff {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : UnconditionalSchauderBasis ℕ ℝ Y) {F : Set ℕ} :
    F ∈ prereqFamily b ↔ F.Finite ∧ ∃ σ : StrongDual ℝ Y, ‖σ‖ ≤ 1 ∧
      ∀ m : ℕ, σ (b m) = ((F ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ) := by
  rw [prereqFamily_def, mem_sep_iff, mem_finiteSubsets_iff]

theorem prereqBlock_mem_prereqFamily {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : UnconditionalSchauderBasis ℕ ℝ Y} (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) (m₀ : ℕ) :
    (prereqBlock m₀ : Set ℕ) ∈ prereqFamily b := by
  rw [mem_prereqFamily_iff]
  refine ⟨(prereqBlock m₀).finite_toSet, b.coord m₀,
    hb_one.norm_coord_le_one hb_norm m₀, fun m ↦ ?_⟩
  by_cases hm : m₀ = m
  · subst hm
    rw [uncondBasis_coord_apply, inter_self, Set.ncard_coe_finset, card_prereqBlock]
    simp only [↓reduceIte]
    push_cast
    exact (div_self (by positivity)).symm
  · rw [uncondBasis_coord_apply]
    have hdisj : (prereqBlock m₀ : Set ℕ) ∩ (prereqBlock m : Set ℕ) = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (pairwise_disjoint_prereqBlock hm)
    simp [hm, hdisj]

theorem isHereditary_prereqFamily {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : UnconditionalSchauderBasis ℕ ℝ Y} (hb_one : IsOneUnconditional b) :
    IsHereditary (prereqFamily b) where
  subset_mem G F hGF hF := by
    rcases (mem_prereqFamily_iff b).mp hF with ⟨hFfin, σ, hσ_norm, hσ_eq⟩
    have hGfin : G.Finite := hFfin.subset hGF
    let S : Finset ℕ := hFfin.toFinset.image prereqBlockIdx
    let w : ℕ → ℝ := fun m ↦ ((G ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)
    have hw_supp : ∀ m ∉ S, w m = 0 := by
      intro m hm
      have hempty : G ∩ (prereqBlock m : Set ℕ) = ∅ := by
        ext k
        simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
        intro hkG hkB
        exact hm (Finset.mem_image.mpr ⟨k, hFfin.mem_toFinset.mpr (hGF hkG),
          prereqBlockIdx_eq_of_mem hkB⟩)
      simp [w, hempty]
    have hw_le : ∀ m ∈ S, |w m| ≤ |σ (b m)| := by
      intro m _
      have hw_nn : 0 ≤ w m := by positivity
      have hle_ncard : (G ∩ (prereqBlock m : Set ℕ)).ncard ≤
          (F ∩ (prereqBlock m : Set ℕ)).ncard :=
        Set.ncard_le_ncard (inter_subset_inter_left _ hGF) ((prereqBlock m).finite_toSet.subset
          inter_subset_right)
      rw [abs_of_nonneg hw_nn, hσ_eq m, abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_ncard) (by positivity)
    obtain ⟨τ, hτ_norm, hτ_eq⟩ := hb_one.exists_dual_of_abs_le σ S w hw_supp hw_le
    exact (mem_prereqFamily_iff b).mpr ⟨hGfin, τ, hτ_norm.trans hσ_norm, hτ_eq⟩

theorem isCover_prereqFamily {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : UnconditionalSchauderBasis ℕ ℝ Y} (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) :
    IsCover (prereqFamily b) :=
  isCover_iff.mpr fun k ↦
    ⟨(prereqBlock (prereqBlockIdx k) : Set ℕ),
      prereqBlock_mem_prereqFamily hb_norm hb_one (prereqBlockIdx k),
      mem_prereqBlock_prereqBlockIdx k⟩

theorem isFHC_prereqFamily {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : UnconditionalSchauderBasis ℕ ℝ Y} (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) :
    IsFHC (prereqFamily b) :=
  let hher := isHereditary_prereqFamily hb_one
  { toIsHereditary := hher
    toIsCover := isCover_prereqFamily hb_norm hb_one
    empty_mem := @IsHereditary.empty_mem _ _ hher
      ⟨(prereqBlock 0 : Set ℕ), prereqBlock_mem_prereqFamily hb_norm hb_one 0⟩
    finite := fun _ hF ↦ ((mem_prereqFamily_iff b).mp hF).1 }

end PrereqFamilyDef

/-! ### 3. Theorem 4.13 (`\label{prere}`, `ZOO-fin.tex:684–718`) -/

section Theorem413

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {b : UnconditionalSchauderBasis ℕ ℝ Y}

/-- Block-average vector $x_m = \chi_{B_m} / |B_m| = 2^{-(m+2)} \sum_{k \in B_m} e_k \in
X_{\mathcal{F}(Y)}$ (`ZOO-fin.tex:685`). -/
def prereqAvgVec (b : UnconditionalSchauderBasis ℕ ℝ Y) (m : ℕ) :
    CombSpace (prereqFamily b) :=
  ((2 ^ (m + 2) : ℝ))⁻¹ •
    ∑ k ∈ prereqBlock m, CombSpace.basisVec (prereqFamily b) k

theorem prereqAvgVec_apply (b : UnconditionalSchauderBasis ℕ ℝ Y)
    (m k : ℕ) :
    prereqAvgVec b m k =
      if k ∈ prereqBlock m then ((2 ^ (m + 2) : ℝ))⁻¹ else 0 := by
  dsimp only [prereqAvgVec]
  rw [CombSpace.smul_apply, CombSpace.sum_apply]
  by_cases hk : k ∈ prereqBlock m
  · rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro j _ hjk
      simp [CombSpace.basisVec_apply_of_ne (prereqFamily b) hjk.symm]
    · intro hnot; exact absurd hk hnot
  · rw [Finset.sum_eq_zero fun j hj ↦ ?_, mul_zero]
    · simp [hk]
    · have hkj : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [CombSpace.basisVec_apply_of_ne (prereqFamily b) hkj]

theorem norm_prereqAvgVec [IsFHC (prereqFamily b)] (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) (m : ℕ) :
    ‖prereqAvgVec b m‖ = 1 := by
  have hsupp : Function.support (prereqAvgVec b m : ℕ → ℝ) = (prereqBlock m : Set ℕ) := by
    ext k
    rw [Function.mem_support, prereqAvgVec_apply]
    by_cases hk : k ∈ prereqBlock m <;> simp [hk]
  have hsupp_mem : Function.support (prereqAvgVec b m : ℕ → ℝ) ∈ prereqFamily b := by
    rw [hsupp]; exact prereqBlock_mem_prereqFamily hb_norm hb_one m
  have huniv : CombSpace.projCLM (prereqFamily b) univ (prereqAvgVec b m) =
      prereqAvgVec b m := by ext k; simp
  rw [← huniv, norm_projCLM_eq_sum_of_support_mem hsupp_mem univ]
  have htoFin : (IsFHC.finite hsupp_mem).toFinset = prereqBlock m := by
    ext k; simp [hsupp]
  rw [htoFin]
  calc ∑ k ∈ prereqBlock m, (univ : Set ℕ).indicator (fun i ↦ |prereqAvgVec b m i|) k
      = ∑ _k ∈ prereqBlock m, ((2 ^ (m + 2) : ℝ))⁻¹ := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Set.indicator_of_mem (mem_univ k), prereqAvgVec_apply]
        simp only [hk, ↓reduceIte]
        exact abs_of_nonneg (inv_nonneg.mpr (by positivity))
    _ = (2 ^ (m + 2) : ℝ) * ((2 ^ (m + 2) : ℝ))⁻¹ := by
        rw [Finset.sum_const, card_prereqBlock, nsmul_eq_mul]; push_cast; rfl
    _ = 1 := mul_inv_cancel₀ (by positivity)

/-- `prereqAvgVec` forms a normalized block basic sequence with respect to $m \mapsto 2^{m+2} - 4$
(`ZOO-fin.tex:685`). -/
theorem isFSuppNormBlockSeq_prereqAvgVec [IsFHC (prereqFamily b)] (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) :
    IsFSuppNormBlockSeq (prereqFamily b) (prereqAvgVec b) (fun m ↦ 2 ^ (m + 2) - 4) := by
  rw [isFSuppNormBlockSeq_def, isNormBlockSeq_def]
  refine ⟨⟨fun m ↦ ?_, norm_prereqAvgVec hb_norm hb_one, fun m ↦ ?_⟩, fun m ↦ ?_⟩
  · have h1 : 4 ≤ 2 ^ (m + 2) := four_le_two_pow_add_two m
    have h2 : 2 ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) := by ring
    omega
  · ext k
    rw [CombSpace.coe_projCLM]
    change coordProj (prereqBlock m : Set ℕ) (prereqAvgVec b m) k = prereqAvgVec b m k
    by_cases hk : k ∈ (prereqBlock m : Set ℕ)
    · exact coordProj_apply_of_mem hk
    · rw [coordProj_apply_of_notMem hk, prereqAvgVec_apply]
      have hknot : k ∉ prereqBlock m := Finset.mem_coe.not.mp hk
      simp [hknot]
  · have hsupp : Function.support (prereqAvgVec b m : ℕ → ℝ) = (prereqBlock m : Set ℕ) := by
      ext k; rw [Function.mem_support, prereqAvgVec_apply]
      by_cases hk : k ∈ prereqBlock m <;> simp [hk]
    rw [hsupp]; exact prereqBlock_mem_prereqFamily hb_norm hb_one m

/-- Upper norm inequality of Theorem 4.13 (`ZOO-fin.tex:689–692`):
$\|\sum_{m \in A} c_m x_m\|_{\mathcal{F}(Y)} \le \|\sum_{m \in A} c_m b_m\|_Y$. -/
theorem norm_sum_prereqAvgVec_le [IsFHC (prereqFamily b)] (hb_one : IsOneUnconditional b)
    (A : Finset ℕ) (c : ℕ → ℝ) :
    ‖∑ m ∈ A, c m • prereqAvgVec b m‖ ≤ ‖∑ m ∈ A, c m • b m‖ := by
  let v : CombSpace (prereqFamily b) := ∑ m ∈ A, c m • prereqAvgVec b m
  have hv_apply (k : ℕ) : v k =
      if prereqBlockIdx k ∈ A then c (prereqBlockIdx k) * ((2 ^ (prereqBlockIdx k + 2) : ℝ))⁻¹
      else 0 := by
    dsimp only [v]
    rw [CombSpace.sum_apply]
    by_cases hkA : prereqBlockIdx k ∈ A
    · rw [Finset.sum_eq_single (prereqBlockIdx k)]
      · simp [hkA, prereqAvgVec_apply, mem_prereqBlock_prereqBlockIdx k]
      · intro m _ hne
        have hnot : k ∉ prereqBlock m := by
          rw [mem_prereqBlock_iff_prereqBlockIdx_eq]; exact hne.symm
        simp [prereqAvgVec_apply, hnot]
      · intro hnot; exact absurd hkA hnot
    · rw [Finset.sum_eq_zero fun m hm ↦ ?_]
      · simp [hkA]
      · have hnot : k ∉ prereqBlock m := by
          rw [mem_prereqBlock_iff_prereqBlockIdx_eq]
          exact fun h ↦ hkA (h ▸ hm)
        simp [prereqAvgVec_apply, hnot]
  rw [CombSpace.norm_le_iff (norm_nonneg _),
    combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ ((mem_prereqFamily_iff b).mp hF).1)]
  refine iSup₂_le fun F hF ↦ ENNReal.ofReal_le_ofReal ?_
  rcases (mem_prereqFamily_iff b).mp hF with ⟨_, σ, hσ_norm, hσ_eq⟩
  have hpart : F.filter (fun k ↦ prereqBlockIdx k ∈ A) =
      A.biUnion (fun m ↦ F ∩ prereqBlock m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter,
      mem_prereqBlock_iff_prereqBlockIdx_eq]
    exact ⟨fun ⟨hkF, hkA⟩ ↦ ⟨prereqBlockIdx k, hkA, hkF, rfl⟩,
      fun ⟨m, hmA, hkF, hkm⟩ ↦ ⟨hkF, hkm ▸ hmA⟩⟩
  have hsum_eq : ∑ k ∈ F, |v k| = ∑ m ∈ A, |c m| * σ (b m) := by
    calc ∑ k ∈ F, |v k|
        = ∑ k ∈ F, if prereqBlockIdx k ∈ A then
            |c (prereqBlockIdx k)| * ((2 ^ (prereqBlockIdx k + 2) : ℝ))⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hv_apply]
          split_ifs
          · rw [abs_mul]
            congr 1
            exact abs_of_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two _))
          · simp
      _ = ∑ k ∈ F.filter (fun k ↦ prereqBlockIdx k ∈ A),
            |c (prereqBlockIdx k)| * ((2 ^ (prereqBlockIdx k + 2) : ℝ))⁻¹ :=
          (Finset.sum_filter ..).symm
      _ = ∑ m ∈ A, ∑ k ∈ F ∩ prereqBlock m,
            |c (prereqBlockIdx k)| * ((2 ^ (prereqBlockIdx k + 2) : ℝ))⁻¹ := by
          rw [hpart, Finset.sum_biUnion]
          intro m₁ _ m₂ _ hne
          refine Disjoint.mono inf_le_right inf_le_right ?_
          exact Finset.disjoint_coe.mp (pairwise_disjoint_prereqBlock hne)
      _ = ∑ m ∈ A, |c m| * σ (b m) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hcongr : ∑ k ∈ F ∩ prereqBlock m,
                |c (prereqBlockIdx k)| * ((2 ^ (prereqBlockIdx k + 2) : ℝ))⁻¹ =
              ∑ _k ∈ F ∩ prereqBlock m, |c m| * ((2 ^ (m + 2) : ℝ))⁻¹ :=
            Finset.sum_congr rfl fun k hk ↦ by
              rw [prereqBlockIdx_eq_of_mem (Finset.mem_inter.mp hk).2]
          have hcard : ((F ∩ prereqBlock m).card : ℝ) =
              (((F : Set ℕ) ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) := by
            rw [← Finset.coe_inter, Set.ncard_coe_finset]
          rw [hcongr, Finset.sum_const, nsmul_eq_mul, hcard, hσ_eq m]
          ring
  rw [hsum_eq]
  let z : Y := ∑ m ∈ A, |c m| • b m
  have hz_eq : ∑ m ∈ A, |c m| * σ (b m) = σ z := by
    dsimp only [z]; rw [map_sum]; simp [map_smul, smul_eq_mul]
  have hz_norm : ‖z‖ ≤ ‖∑ m ∈ A, c m • b m‖ :=
    hb_one A (fun m ↦ |c m|) c fun m _ ↦ by rw [abs_abs]
  calc ∑ m ∈ A, |c m| * σ (b m) = σ z := hz_eq
    _ ≤ |σ z| := le_abs_self _
    _ = ‖σ z‖ := rfl
    _ ≤ ‖σ‖ * ‖z‖ := σ.le_opNorm z
    _ ≤ 1 * ‖∑ m ∈ A, c m • b m‖ := mul_le_mul hσ_norm hz_norm (norm_nonneg z) zero_le_one
    _ = ‖∑ m ∈ A, c m • b m‖ := one_mul _

/-- Lower norm inequality of Theorem 4.13 (`ZOO-fin.tex:694–704`):
$\frac{1}{2} \|\sum_{m \in A} c_m b_m\|_Y \le \|\sum_{m \in A} c_m x_m\|_{\mathcal{F}(Y)}$. -/
theorem half_norm_sum_le_norm_sum_prereqAvgVec [IsFHC (prereqFamily b)]
    (hb_norm : b.IsNormalized) (hb_one : IsOneUnconditional b) (A : Finset ℕ) (c : ℕ → ℝ) :
    (1 / 2 : ℝ) * ‖∑ m ∈ A, c m • b m‖ ≤
      ‖∑ m ∈ A, c m • prereqAvgVec b m‖ := by
  let y : Y := ∑ m ∈ A, c m • b m
  let v : CombSpace (prereqFamily b) := ∑ m ∈ A, c m • prereqAvgVec b m
  obtain ⟨σ, hσ_norm, hσ_y⟩ := exists_dual_vector'' (𝕜 := ℝ) y
  let r : ℕ → ℕ := fun m ↦ ⌊|σ (b m)| * (2 ^ (m + 2) : ℝ)⌋₊
  have hr_le (m : ℕ) : r m ≤ (prereqBlock m).card := by
    rw [card_prereqBlock]
    have hbm_norm : ‖b m‖ = 1 := GeneralSchauderBasis.isNormalized_iff.mp hb_norm m
    have hbm : |σ (b m)| ≤ 1 := by
      calc |σ (b m)| = ‖σ (b m)‖ := rfl
        _ ≤ ‖σ‖ * ‖b m‖ := σ.le_opNorm (b m)
        _ ≤ 1 * 1 := mul_le_mul hσ_norm hbm_norm.le (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    exact Nat.floor_le_of_le (by
      push_cast
      calc |σ (b m)| * (2 ^ (m + 2) : ℝ) ≤ 1 * (2 ^ (m + 2) : ℝ) :=
            mul_le_mul_of_nonneg_right hbm (by positivity)
        _ = (2 ^ (m + 2) : ℝ) := one_mul _)
  choose Fm hFm_sub hFm_card using fun m ↦ (prereqBlock m).exists_subset_card_eq (hr_le m)
  let F : Finset ℕ := A.biUnion Fm
  have hF_inter (m : ℕ) : ((F : Set ℕ) ∩ (prereqBlock m : Set ℕ)) =
      if m ∈ A then (Fm m : Set ℕ) else ∅ := by
    ext k
    simp only [F, Finset.coe_biUnion, mem_iUnion, mem_inter_iff, Finset.mem_coe]
    split_ifs with hmA
    · refine ⟨fun ⟨⟨m', hm'A, hkFm'⟩, hkBm⟩ ↦ ?_, fun hkFm ↦ ⟨⟨m, hmA, hkFm⟩, hFm_sub m hkFm⟩⟩
      have heq : m' = m := by
        rw [← prereqBlockIdx_eq_of_mem (hFm_sub m' hkFm'), prereqBlockIdx_eq_of_mem hkBm]
      exact heq ▸ hkFm'
    · simp only [mem_empty_iff_false, iff_false, not_and]
      rintro ⟨m', hm'A, hkFm'⟩ hkBm
      have heq : m' = m := by
        rw [← prereqBlockIdx_eq_of_mem (hFm_sub m' hkFm'), prereqBlockIdx_eq_of_mem hkBm]
      exact hmA (heq ▸ hm'A)
  have hF_mem : (F : Set ℕ) ∈ prereqFamily b := by
    rw [mem_prereqFamily_iff]
    refine ⟨F.finite_toSet, ?_⟩
    let w : ℕ → ℝ :=
      fun m ↦ (((F : Set ℕ) ∩ (prereqBlock m : Set ℕ)).ncard : ℝ) / (2 ^ (m + 2) : ℝ)
    have hw_supp : ∀ m ∉ A, w m = 0 := fun m hm ↦ by
      dsimp only [w]
      have hem : (F : Set ℕ) ∩ (prereqBlock m : Set ℕ) = ∅ := by simp [hF_inter m, hm]
      simp [hem]
    have hw_le : ∀ m ∈ A, |w m| ≤ |σ (b m)| := by
      intro m hm
      have hden_pos : (0 : ℝ) < (2 ^ (m + 2) : ℝ) := by positivity
      have hw_nn : 0 ≤ w m := div_nonneg (Nat.cast_nonneg _) hden_pos.le
      rw [abs_of_nonneg hw_nn]
      dsimp only [w]
      have hset : (F : Set ℕ) ∩ (prereqBlock m : Set ℕ) = (Fm m : Set ℕ) := by
        simp [hF_inter m, hm]
      rw [hset, Set.ncard_coe_finset, hFm_card m, div_le_iff₀ hden_pos]
      exact Nat.floor_le (by positivity)
    obtain ⟨τ, hτ_norm, hτ_eq⟩ := hb_one.exists_dual_of_abs_le σ A w hw_supp hw_le
    exact ⟨τ, hτ_norm.trans hσ_norm, hτ_eq⟩
  have hsum_F_le : ∑ m ∈ A, |c m| * ((r m : ℝ) / (2 ^ (m + 2) : ℝ)) ≤ ‖v‖ := by
    have hsum_v : ∑ k ∈ F, |v k| = ∑ m ∈ A, |c m| * ((r m : ℝ) / (2 ^ (m + 2) : ℝ)) := by
      dsimp only [F]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun m hmA ↦ ?_
        have hcongr : ∑ k ∈ Fm m, |v k| =
            ∑ _k ∈ Fm m, |c m| * ((2 ^ (m + 2) : ℝ))⁻¹ := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkBm : k ∈ prereqBlock m := hFm_sub m hk
          have hvk : v k = c m * ((2 ^ (m + 2) : ℝ))⁻¹ := by
            dsimp only [v]
            rw [CombSpace.sum_apply, Finset.sum_eq_single m]
            · simp [prereqAvgVec_apply, hkBm]
            · intro j _ hjm
              have hnot : k ∉ prereqBlock j := fun h ↦
                hjm ((prereqBlockIdx_eq_of_mem h).symm.trans (prereqBlockIdx_eq_of_mem hkBm))
              simp [prereqAvgVec_apply, hnot]
            · intro hnot; exact absurd hmA hnot
          rw [hvk, abs_mul]
          have hpos : |((2 ^ (m + 2) : ℝ))⁻¹| = ((2 ^ (m + 2) : ℝ))⁻¹ :=
            abs_of_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two _))
          rw [hpos]
        rw [hcongr, Finset.sum_const, hFm_card m, nsmul_eq_mul, div_eq_mul_inv]
        ring
      · intro m₁ _ m₂ _ hne
        exact Disjoint.mono (hFm_sub m₁) (hFm_sub m₂)
          (Finset.disjoint_coe.mp (pairwise_disjoint_prereqBlock hne))
    rw [← hsum_v, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg v), CombSpace.ofReal_norm,
      combENorm_eq_iSup_finset]
    exact le_iSup₂_of_le (F : Set ℕ) hF_mem (le_iSup₂_of_le F Subset.rfl le_rfl)
  have hcoord_le (m : ℕ) (hmA : m ∈ A) : |c m| ≤ ‖y‖ := by
    have hcoord_eq : b.coord m y = c m := by
      dsimp only [y]
      exact GeneralSchauderBasis.coord_sum b c hmA
    calc |c m| = ‖b.coord m y‖ := by rw [hcoord_eq]; rfl
      _ ≤ ‖b.coord m‖ * ‖y‖ := (b.coord m).le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right (hb_one.norm_coord_le_one hb_norm m) (norm_nonneg y)
      _ = ‖y‖ := one_mul _
  have hy_le : ‖y‖ ≤ ‖v‖ + (1 / 2 : ℝ) * ‖y‖ := by
    calc ‖y‖ = σ y := hσ_y.symm
      _ = ∑ m ∈ A, c m * σ (b m) := by dsimp only [y]; rw [map_sum]; simp [map_smul, smul_eq_mul]
      _ ≤ ∑ m ∈ A, |c m * σ (b m)| := Finset.sum_le_sum fun m _ ↦ le_abs_self _
      _ = ∑ m ∈ A, |c m| * |σ (b m)| := Finset.sum_congr rfl fun m _ ↦ abs_mul _ _
      _ ≤ ∑ m ∈ A, (|c m| * ((r m : ℝ) / (2 ^ (m + 2) : ℝ)) +
            |c m| * ((1 : ℝ) / (2 ^ (m + 2) : ℝ))) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hlt : |σ (b m)| ≤ ((r m : ℝ) + 1) / (2 ^ (m + 2) : ℝ) := by
            rw [le_div_iff₀ (by positivity)]
            exact (Nat.lt_floor_add_one _).le
          calc |c m| * |σ (b m)|
              ≤ |c m| * (((r m : ℝ) + 1) / (2 ^ (m + 2) : ℝ)) :=
                mul_le_mul_of_nonneg_left hlt (abs_nonneg _)
            _ = |c m| * ((r m : ℝ) / (2 ^ (m + 2) : ℝ)) +
                  |c m| * ((1 : ℝ) / (2 ^ (m + 2) : ℝ)) := by ring
      _ = (∑ m ∈ A, |c m| * ((r m : ℝ) / (2 ^ (m + 2) : ℝ))) +
            ∑ m ∈ A, |c m| * ((1 : ℝ) / (2 ^ (m + 2) : ℝ)) := Finset.sum_add_distrib
      _ ≤ ‖v‖ + ∑ m ∈ A, ‖y‖ * ((1 : ℝ) / (2 ^ (m + 2) : ℝ)) :=
          add_le_add hsum_F_le (Finset.sum_le_sum fun m hmA ↦
            mul_le_mul_of_nonneg_right (hcoord_le m hmA) (by positivity))
      _ = ‖v‖ + ‖y‖ * ∑ m ∈ A, (1 : ℝ) / (2 ^ (m + 2) : ℝ) := by rw [Finset.mul_sum]
      _ ≤ ‖v‖ + ‖y‖ * (1 / 2 : ℝ) :=
          add_le_add_right (mul_le_mul_of_nonneg_left (sum_inv_two_pow_add_two_le_half A)
            (norm_nonneg y)) ‖v‖
      _ = ‖v‖ + (1 / 2 : ℝ) * ‖y‖ := by ring
  linarith

/-- Pointwise block-averaging operator $T : \mathbb{R}^{\mathbb{N}} \to \mathbb{R}^{\mathbb{N}}$
replacing $x$ on each $B_m$ by its arithmetic mean over $B_m$ (`ZOO-fin.tex:707`). -/
def prereqBlockMeanSeq (x : ℕ → ℝ) (k : ℕ) : ℝ :=
  let m := prereqBlockIdx k
  ((2 ^ (m + 2) : ℝ))⁻¹ * ∑ i ∈ prereqBlock m, x i

theorem prereqBlockMeanSeq_apply_of_mem (x : ℕ → ℝ) {m k : ℕ} (hk : k ∈ prereqBlock m) :
    prereqBlockMeanSeq x k = ((2 ^ (m + 2) : ℝ))⁻¹ * ∑ i ∈ prereqBlock m, x i := by
  simp only [prereqBlockMeanSeq, prereqBlockIdx_eq_of_mem hk]

/-- Extended-norm contractivity $\|T(x)\|_{\mathcal{F}(Y)} \le \|x\|_{\mathcal{F}(Y)}$
(`ZOO-fin.tex:710–715`). -/
theorem combENorm_prereqBlockMeanSeq_le (b : UnconditionalSchauderBasis ℕ ℝ Y) (x : ℕ → ℝ) :
    combENorm (prereqFamily b) (prereqBlockMeanSeq x) ≤ combENorm (prereqFamily b) x := by
  rw [combENorm_eq_iSup_of_forall_finite (fun _ hF ↦ ((mem_prereqFamily_iff b).mp hF).1)]
  refine iSup₂_le fun F hF ↦ ?_
  rcases (mem_prereqFamily_iff b).mp hF with ⟨_, σ, hσ_norm, hσ_eq⟩
  let S : Finset ℕ := F.image prereqBlockIdx
  let r : ℕ → ℕ := fun m ↦ (F ∩ prereqBlock m).card
  have hr_le (m : ℕ) : r m ≤ (prereqBlock m).card :=
    Finset.card_le_card Finset.inter_subset_right
  choose Em hEm_sub hEm_card hEm_sum using fun m ↦
    exists_powersetCard_sum_ge (prereqBlock m) (hr_le m) (fun i ↦ |x i|)
  let E : Finset ℕ := S.biUnion Em
  have hE_inter (m : ℕ) : ((E : Set ℕ) ∩ (prereqBlock m : Set ℕ)).ncard =
      ((F : Set ℕ) ∩ (prereqBlock m : Set ℕ)).ncard := by
    by_cases hmS : m ∈ S
    · have hsetE : ((E : Set ℕ) ∩ (prereqBlock m : Set ℕ)) = (Em m : Set ℕ) := by
        ext k
        simp only [E, Finset.coe_biUnion, mem_iUnion, mem_inter_iff, Finset.mem_coe]
        refine ⟨fun ⟨⟨m', _, hkEm'⟩, hkBm⟩ ↦ ?_, fun hkEm ↦ ⟨⟨m, hmS, hkEm⟩, hEm_sub m hkEm⟩⟩
        have heq : m' = m := by
          rw [← prereqBlockIdx_eq_of_mem (hEm_sub m' hkEm'), prereqBlockIdx_eq_of_mem hkBm]
        exact heq ▸ hkEm'
      rw [hsetE, Set.ncard_coe_finset, hEm_card m, ← Finset.coe_inter, Set.ncard_coe_finset]
    · have hemptyE : (E : Set ℕ) ∩ (prereqBlock m : Set ℕ) = ∅ := by
        ext k
        simp only [E, Finset.coe_biUnion, mem_iUnion, mem_inter_iff, Finset.mem_coe,
          mem_empty_iff_false, iff_false, not_and]
        rintro ⟨m', hm'S, hkEm'⟩ hkBm
        have heq : m' = m := by
          rw [← prereqBlockIdx_eq_of_mem (hEm_sub m' hkEm'), prereqBlockIdx_eq_of_mem hkBm]
        exact hmS (heq ▸ hm'S)
      have hemptyF : (F : Set ℕ) ∩ (prereqBlock m : Set ℕ) = ∅ := by
        ext k
        simp only [mem_inter_iff, Finset.mem_coe, mem_empty_iff_false, iff_false, not_and]
        intro hkF hkBm
        exact hmS (Finset.mem_image.mpr ⟨k, hkF, prereqBlockIdx_eq_of_mem hkBm⟩)
      rw [hemptyE, hemptyF]
  have hE_mem : (E : Set ℕ) ∈ prereqFamily b :=
    (mem_prereqFamily_iff b).mpr ⟨E.finite_toSet, σ, hσ_norm, fun m ↦ by
      rw [hE_inter m, hσ_eq m]⟩
  have hpart : F = S.biUnion (fun m ↦ F ∩ prereqBlock m) := by
    ext k
    simp only [S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_inter]
    exact ⟨fun hkF ↦ ⟨prereqBlockIdx k, ⟨k, hkF, rfl⟩, hkF, mem_prereqBlock_prereqBlockIdx k⟩,
      fun ⟨_, _, hkF, _⟩ ↦ hkF⟩
  have hsum_le : ∑ k ∈ F, |prereqBlockMeanSeq x k| ≤ ∑ k ∈ E, |x k| := by
    rw [hpart, Finset.sum_biUnion, Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun m _ ↦ ?_
      have hterm : ∑ k ∈ F ∩ prereqBlock m, |prereqBlockMeanSeq x k| =
          (r m : ℝ) * (((2 ^ (m + 2) : ℝ))⁻¹ * |∑ i ∈ prereqBlock m, x i|) := by
        have hcongr : ∑ k ∈ F ∩ prereqBlock m, |prereqBlockMeanSeq x k| =
            ∑ _k ∈ F ∩ prereqBlock m,
              ((2 ^ (m + 2) : ℝ))⁻¹ * |∑ i ∈ prereqBlock m, x i| :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [prereqBlockMeanSeq_apply_of_mem x (Finset.mem_inter.mp hk).2, abs_mul,
              abs_of_nonneg (by positivity)]
        rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have htri : |∑ i ∈ prereqBlock m, x i| ≤ ∑ i ∈ prereqBlock m, |x i| :=
        Finset.abs_sum_le_sum_abs _ _
      have hcard_pos : (0 : ℝ) < (2 ^ (m + 2) : ℝ) := by positivity
      have havg : (r m : ℝ) * (((2 ^ (m + 2) : ℝ))⁻¹ * ∑ i ∈ prereqBlock m, |x i|) ≤
          ∑ i ∈ Em m, |x i| := by
        have hm1 := hEm_sum m
        rw [card_prereqBlock] at hm1
        push_cast at hm1
        exact le_of_mul_le_mul_left (by
          calc (2 ^ (m + 2) : ℝ) *
                ((r m : ℝ) * (((2 ^ (m + 2) : ℝ))⁻¹ * ∑ i ∈ prereqBlock m, |x i|))
              = (r m : ℝ) * ∑ i ∈ prereqBlock m, |x i| := by field_simp
            _ ≤ (2 ^ (m + 2) : ℝ) * ∑ i ∈ Em m, |x i| := hm1) hcard_pos
      rw [hterm]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htri (by positivity)) (Nat.cast_nonneg _)).trans havg
    · intro m₁ _ m₂ _ hne
      exact Disjoint.mono (hEm_sub m₁) (hEm_sub m₂)
        (Finset.disjoint_coe.mp (pairwise_disjoint_prereqBlock hne))
    · intro m₁ _ m₂ _ hne
      exact Disjoint.mono inf_le_right inf_le_right
        (Finset.disjoint_coe.mp (pairwise_disjoint_prereqBlock hne))
  refine (ENNReal.ofReal_le_ofReal hsum_le).trans ?_
  rw [combENorm_eq_iSup_finset]
  exact le_iSup₂_of_le (E : Set ℕ) hE_mem (le_iSup₂_of_le E Subset.rfl le_rfl)

theorem isExhMem_prereqBlockMeanSeq {x : ℕ → ℝ} (hx : IsExhMem (prereqFamily b) x) :
    IsExhMem (prereqFamily b) (prereqBlockMeanSeq x) := by
  refine isExhMem_iff_forall_pos.mpr fun ε hε ↦ ?_
  obtain ⟨E₀, hE₀⟩ := isExhMem_iff_forall_pos.mp hx ε hε
  let M : Finset ℕ := E₀.image prereqBlockIdx
  let U : Finset ℕ := M.biUnion prereqBlock
  have hE₀_sub_U : E₀ ⊆ U := fun k hk ↦
    Finset.mem_biUnion.mpr ⟨prereqBlockIdx k, Finset.mem_image_of_mem _ hk,
      mem_prereqBlock_prereqBlockIdx k⟩
  refine ⟨U, ?_⟩
  have hcomm : coordProj (U : Set ℕ)ᶜ (prereqBlockMeanSeq x) =
      prereqBlockMeanSeq (coordProj (U : Set ℕ)ᶜ x) := by
    ext k
    let m := prereqBlockIdx k
    by_cases hm : m ∈ M
    · have hkU : k ∈ (U : Set ℕ) :=
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, hm, mem_prereqBlock_prereqBlockIdx k⟩)
      have hallU : ∀ i ∈ prereqBlock m, i ∈ (U : Set ℕ) := fun i hi ↦
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨m, hm, hi⟩)
      rw [coordProj_apply_of_notMem (by simp [hkU]),
        prereqBlockMeanSeq_apply_of_mem _ (mem_prereqBlock_prereqBlockIdx k),
        Finset.sum_eq_zero fun i hi ↦ coordProj_apply_of_notMem (by simp [hallU i hi]), mul_zero]
    · have hkU : k ∈ (U : Set ℕ)ᶜ := by
        rw [mem_compl_iff, Finset.mem_coe]
        intro hk
        obtain ⟨m', hm'M, hkBm'⟩ := Finset.mem_biUnion.mp hk
        have heq : m' = m := (prereqBlockIdx_eq_of_mem hkBm').symm
        exact hm (heq ▸ hm'M)
      have hall_compl : ∀ i ∈ prereqBlock m, i ∈ (U : Set ℕ)ᶜ := fun i hi ↦ by
        rw [mem_compl_iff, Finset.mem_coe]
        intro hiU
        obtain ⟨m', hm'M, hiBm'⟩ := Finset.mem_biUnion.mp hiU
        have heq : m' = m := (prereqBlockIdx_eq_of_mem hiBm').symm.trans
          (prereqBlockIdx_eq_of_mem hi)
        exact hm (heq ▸ hm'M)
      rw [coordProj_apply_of_mem hkU,
        prereqBlockMeanSeq_apply_of_mem _ (mem_prereqBlock_prereqBlockIdx k),
        prereqBlockMeanSeq_apply_of_mem _ (mem_prereqBlock_prereqBlockIdx k)]
      congr 1
      exact Finset.sum_congr rfl fun i hi ↦ (coordProj_apply_of_mem (hall_compl i hi)).symm
  calc combENorm (prereqFamily b) (coordProj (U : Set ℕ)ᶜ (prereqBlockMeanSeq x))
      = combENorm (prereqFamily b) (prereqBlockMeanSeq (coordProj (U : Set ℕ)ᶜ x)) := by
        rw [hcomm]
    _ ≤ combENorm (prereqFamily b) (coordProj (U : Set ℕ)ᶜ x) :=
        combENorm_prereqBlockMeanSeq_le b _
    _ ≤ combENorm (prereqFamily b) (coordProj (E₀ : Set ℕ)ᶜ x) :=
        combENorm_mono_pointwise _ fun k ↦ by
          by_cases hkU : k ∈ (U : Set ℕ)
          · simp [hkU]
          · have hkE₀ : k ∉ (E₀ : Set ℕ) := fun h ↦ hkU (hE₀_sub_U h)
            simp [hkU, hkE₀]
    _ < ENNReal.ofReal ε := hE₀

/-- Continuous norm-$1$ block-averaging projection
$T : X_{\mathcal{F}(Y)} \toL[\mathbb{R}] X_{\mathcal{F}(Y)}$ (`ZOO-fin.tex:707–718`). -/
def prereqAvgProjCLM (b : UnconditionalSchauderBasis ℕ ℝ Y) [IsFHC (prereqFamily b)] :
    CombSpace (prereqFamily b) →L[ℝ] CombSpace (prereqFamily b) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨prereqBlockMeanSeq x, isExhMem_prereqBlockMeanSeq x.isExhMem⟩
      map_add' := fun x y ↦ by
        ext k
        simp [prereqBlockMeanSeq, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c x ↦ by
        ext k
        simp only [RingHom.id_apply, CombSpace.smul_apply, prereqBlockMeanSeq]
        rw [← Finset.mul_sum]; ring }
    1
    fun x ↦ by
      rw [one_mul, CombSpace.norm_def, CombSpace.norm_def]
      exact ENNReal.toReal_mono x.combENorm_ne_top
        (combENorm_prereqBlockMeanSeq_le b x)

theorem norm_prereqAvgProjCLM_le (b : UnconditionalSchauderBasis ℕ ℝ Y) [IsFHC (prereqFamily b)] :
    ‖prereqAvgProjCLM b‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

@[simp]
theorem prereqAvgProjCLM_idem (b : UnconditionalSchauderBasis ℕ ℝ Y) [IsFHC (prereqFamily b)]
    (x : CombSpace (prereqFamily b)) :
    prereqAvgProjCLM b (prereqAvgProjCLM b x) = prereqAvgProjCLM b x := by
  ext k
  change prereqBlockMeanSeq (prereqBlockMeanSeq x) k = prereqBlockMeanSeq x k
  let m := prereqBlockIdx k
  rw [prereqBlockMeanSeq_apply_of_mem _ (mem_prereqBlock_prereqBlockIdx k),
    prereqBlockMeanSeq_apply_of_mem _ (mem_prereqBlock_prereqBlockIdx k)]
  have hconst : ∑ i ∈ prereqBlock m, prereqBlockMeanSeq x i =
      ∑ _i ∈ prereqBlock m, ((2 ^ (m + 2) : ℝ))⁻¹ * ∑ j ∈ prereqBlock m, x j :=
    Finset.sum_congr rfl fun i hi ↦ prereqBlockMeanSeq_apply_of_mem x hi
  rw [hconst, Finset.sum_const, card_prereqBlock, nsmul_eq_mul]
  dsimp only [m]
  push_cast
  have hne : (2 ^ (prereqBlockIdx k + 2) : ℝ) ≠ 0 := by positivity
  field_simp

@[simp]
theorem prereqAvgProjCLM_prereqAvgVec (b : UnconditionalSchauderBasis ℕ ℝ Y)
    [IsFHC (prereqFamily b)] (m : ℕ) :
    prereqAvgProjCLM b (prereqAvgVec b m) = prereqAvgVec b m := by
  ext k
  change prereqBlockMeanSeq (prereqAvgVec b m) k = prereqAvgVec b m k
  rw [prereqBlockMeanSeq_apply_of_mem _ (mem_prereqBlock_prereqBlockIdx k), prereqAvgVec_apply]
  by_cases hm' : prereqBlockIdx k = m
  · rw [hm']
    have hk : k ∈ prereqBlock m := hm' ▸ mem_prereqBlock_prereqBlockIdx k
    have hsum : ∑ i ∈ prereqBlock m, prereqAvgVec b m i = 1 := by
      have hc : ∑ i ∈ prereqBlock m, prereqAvgVec b m i =
          ∑ _i ∈ prereqBlock m, ((2 ^ (m + 2) : ℝ))⁻¹ :=
        Finset.sum_congr rfl fun i hi ↦ by simp [prereqAvgVec_apply, hi]
      rw [hc, Finset.sum_const, card_prereqBlock, nsmul_eq_mul]
      push_cast
      exact mul_inv_cancel₀ (by positivity)
    rw [hsum, mul_one]
    simp [hk]
  · have hknot : k ∉ prereqBlock m := by
      rw [mem_prereqBlock_iff_prereqBlockIdx_eq]; exact hm'
    have hsum0 : ∑ i ∈ prereqBlock (prereqBlockIdx k), prereqAvgVec b m i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hinot : i ∉ prereqBlock m := by
          rw [mem_prereqBlock_iff_prereqBlockIdx_eq, prereqBlockIdx_eq_of_mem hi]; exact hm'
        simp [prereqAvgVec_apply, hinot]
    rw [hsum0, mul_zero]
    simp [hknot]

private theorem cauchySeq_prereqEmbedPartSum [IsFHC (prereqFamily b)]
    (hb_one : IsOneUnconditional b) (y : Y) :
    CauchySeq (fun N : ℕ ↦ ∑ m ∈ Finset.range N, b.coord m y • prereqAvgVec b m) := by
  let partSum (N : ℕ) : CombSpace (prereqFamily b) :=
    ∑ m ∈ Finset.range N, b.coord m y • prereqAvgVec b m
  have hpart_diff (M N : ℕ) :
      ‖partSum M - partSum N‖ ≤ ‖b.proj (Finset.range M) y - b.proj (Finset.range N) y‖ := by
    let S := Finset.range M ∪ Finset.range N
    let coeff (m : ℕ) : ℝ :=
      (if m ∈ Finset.range M then b.coord m y else 0) -
        (if m ∈ Finset.range N then b.coord m y else 0)
    have h1 : partSum M - partSum N = ∑ m ∈ S, coeff m • prereqAvgVec b m := by
      dsimp only [partSum, coeff]
      simp only [sub_smul, Finset.sum_sub_distrib]
      have hM : ∑ m ∈ Finset.range M, b.coord m y • prereqAvgVec b m =
          ∑ m ∈ S, (if m ∈ Finset.range M then b.coord m y else 0) • prereqAvgVec b m := by
        calc ∑ m ∈ Finset.range M, b.coord m y • prereqAvgVec b m
            = ∑ m ∈ S.filter (· ∈ Finset.range M), b.coord m y • prereqAvgVec b m := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left]
          _ = ∑ m ∈ S, (if m ∈ Finset.range M then b.coord m y else 0) • prereqAvgVec b m := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      have hN : ∑ m ∈ Finset.range N, b.coord m y • prereqAvgVec b m =
          ∑ m ∈ S, (if m ∈ Finset.range N then b.coord m y else 0) • prereqAvgVec b m := by
        calc ∑ m ∈ Finset.range N, b.coord m y • prereqAvgVec b m
            = ∑ m ∈ S.filter (· ∈ Finset.range N), b.coord m y • prereqAvgVec b m := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_right]
          _ = ∑ m ∈ S, (if m ∈ Finset.range N then b.coord m y else 0) • prereqAvgVec b m := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      rw [hM, hN]
    have h2 : b.proj (Finset.range M) y - b.proj (Finset.range N) y =
        ∑ m ∈ S, coeff m • b m := by
      simp only [GeneralSchauderBasis.proj_apply, coeff, sub_smul, Finset.sum_sub_distrib]
      have hM : ∑ m ∈ Finset.range M, b.coord m y • b m =
          ∑ m ∈ S, (if m ∈ Finset.range M then b.coord m y else 0) • b m := by
        calc ∑ m ∈ Finset.range M, b.coord m y • b m
            = ∑ m ∈ S.filter (· ∈ Finset.range M), b.coord m y • b m := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_left]
          _ = ∑ m ∈ S, (if m ∈ Finset.range M then b.coord m y else 0) • b m := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      have hN : ∑ m ∈ Finset.range N, b.coord m y • b m =
          ∑ m ∈ S, (if m ∈ Finset.range N then b.coord m y else 0) • b m := by
        calc ∑ m ∈ Finset.range N, b.coord m y • b m
            = ∑ m ∈ S.filter (· ∈ Finset.range N), b.coord m y • b m := by
              rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr Finset.subset_union_right]
          _ = ∑ m ∈ S, (if m ∈ Finset.range N then b.coord m y else 0) • b m := by
              rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ by split_ifs <;> simp
      rw [hM, hN]
    rw [h1, h2]
    exact norm_sum_prereqAvgVec_le hb_one S coeff
  have hproj_cauchy := (tendsto_proj_range_uncond b y).cauchySeq
  rw [Metric.cauchySeq_iff] at hproj_cauchy ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hproj_cauchy ε hε
  refine ⟨N₀, fun M hM N hN ↦ ?_⟩
  rw [dist_eq_norm]
  exact (hpart_diff M N).trans_lt (by simpa [dist_eq_norm] using hN₀ M hM N hN)

private theorem prereqRetractPart_eq [IsFHC (prereqFamily b)] (S : Finset ℕ)
    (x : CombSpace (prereqFamily b)) :
    ∑ m ∈ S, (∑ i ∈ prereqBlock m, x i) • prereqAvgVec b m =
      CombSpace.projCLM (prereqFamily b) (S.biUnion prereqBlock : Finset ℕ)
        (prereqAvgProjCLM b x) := by
  let blockSum (m : ℕ) : ℝ := ∑ i ∈ prereqBlock m, x i
  let U : Set ℕ := (S.biUnion prereqBlock : Finset ℕ)
  ext k
  rw [CombSpace.sum_apply, CombSpace.coe_projCLM]
  let m₀ := prereqBlockIdx k
  by_cases hm₀ : m₀ ∈ S
  · have hkU : k ∈ U := Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
      ⟨m₀, hm₀, mem_prereqBlock_prereqBlockIdx k⟩)
    rw [coordProj_apply_of_mem hkU, Finset.sum_eq_single m₀]
    · change blockSum m₀ * prereqAvgVec b m₀ k = prereqBlockMeanSeq x k
      have hk : k ∈ prereqBlock m₀ := mem_prereqBlock_prereqBlockIdx k
      rw [prereqAvgVec_apply, prereqBlockMeanSeq_apply_of_mem x hk]
      simp only [hk, ↓reduceIte, blockSum]
      ring
    · intro m _ hne
      have hknot : k ∉ prereqBlock m := by
        rw [mem_prereqBlock_iff_prereqBlockIdx_eq]; exact hne.symm
      simp [prereqAvgVec_apply, hknot]
    · intro hnot; exact absurd hm₀ hnot
  · have hkU : k ∉ U := by
      rw [Finset.mem_coe]
      intro hk
      obtain ⟨m', hm'S, hkBm'⟩ := Finset.mem_biUnion.mp hk
      have heq : m' = m₀ := (prereqBlockIdx_eq_of_mem hkBm').symm
      exact hm₀ (heq ▸ hm'S)
    rw [coordProj_apply_of_notMem hkU, Finset.sum_eq_zero fun m hmS ↦ ?_]
    have hknot : k ∉ prereqBlock m := by
      rw [mem_prereqBlock_iff_prereqBlockIdx_eq]
      intro h
      have heq : m = m₀ := h.symm
      exact hm₀ (heq ▸ hmS)
    simp [prereqAvgVec_apply, hknot]

/-- Embedding $J : Y \toL[\mathbb{R}] X_{\mathcal{F}(Y)}$ sending $b_m \mapsto x_m =
\chi_{B_m} / |B_m|$, satisfying $\frac{1}{2}\|y\|_Y \le \|J(y)\|_{\mathcal{F}(Y)} \le \|y\|_Y$. -/
def prereqEmbedCLM [IsFHC (prereqFamily b)] (hb_one : IsOneUnconditional b) :
    Y →L[ℝ] CombSpace (prereqFamily b) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦
        (cauchySeq_tendsto_of_complete (cauchySeq_prereqEmbedPartSum hb_one y)).choose
      map_add' := fun x y ↦ tendsto_nhds_unique
        (cauchySeq_tendsto_of_complete
          (cauchySeq_prereqEmbedPartSum hb_one (x + y))).choose_spec <| by
          have hadd : (fun N ↦ ∑ m ∈ Finset.range N, b.coord m (x + y) • prereqAvgVec b m) =
              fun N ↦ (∑ m ∈ Finset.range N, b.coord m x • prereqAvgVec b m) +
                (∑ m ∈ Finset.range N, b.coord m y • prereqAvgVec b m) := by
            ext N k; simp [map_add, add_smul, Finset.sum_add_distrib]
          rw [hadd]
          exact (cauchySeq_tendsto_of_complete
              (cauchySeq_prereqEmbedPartSum hb_one x)).choose_spec.add
            (cauchySeq_tendsto_of_complete
              (cauchySeq_prereqEmbedPartSum hb_one y)).choose_spec
      map_smul' := fun c x ↦ tendsto_nhds_unique
        (cauchySeq_tendsto_of_complete
          (cauchySeq_prereqEmbedPartSum hb_one (c • x))).choose_spec <| by
          have hsmul : (fun N ↦ ∑ m ∈ Finset.range N, b.coord m (c • x) • prereqAvgVec b m) =
              fun N ↦ c • ∑ m ∈ Finset.range N, b.coord m x • prereqAvgVec b m := by
            ext N k; simp [map_smul, mul_smul, Finset.smul_sum]
          rw [hsmul]
          exact (cauchySeq_tendsto_of_complete
            (cauchySeq_prereqEmbedPartSum hb_one x)).choose_spec.const_smul c }
    1
    fun y ↦ by
      rw [one_mul]
      have hproj_conv : Tendsto (fun N : ℕ ↦ ‖b.proj (Finset.range N) y‖) atTop (𝓝 ‖y‖) :=
        (tendsto_proj_range_uncond b y).norm
      refine le_of_tendsto_of_tendsto
        (cauchySeq_tendsto_of_complete (cauchySeq_prereqEmbedPartSum hb_one y)).choose_spec.norm
        hproj_conv (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
      simpa [GeneralSchauderBasis.proj_apply] using
        norm_sum_prereqAvgVec_le hb_one (Finset.range N) (fun m ↦ b.coord m y)

theorem tendsto_partSum_prereqEmbedCLM [IsFHC (prereqFamily b)] (hb_one : IsOneUnconditional b)
    (y : Y) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, b.coord m y • prereqAvgVec b m)
      atTop (𝓝 (prereqEmbedCLM hb_one y)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_prereqEmbedPartSum hb_one y)).choose_spec

@[simp]
theorem prereqEmbedCLM_basis [IsFHC (prereqFamily b)] (hb_one : IsOneUnconditional b) (m : ℕ) :
    prereqEmbedCLM hb_one (b m) = prereqAvgVec b m := by
  refine tendsto_nhds_unique (tendsto_partSum_prereqEmbedCLM hb_one (b m)) ?_
  refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN ↦ ?_
  rw [Finset.sum_eq_single m]
  · simp [uncondBasis_coord_apply]
  · intro j _ hjm
    simp [uncondBasis_coord_apply, hjm]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega : m < N)) hnot

theorem norm_prereqEmbedCLM_le [IsFHC (prereqFamily b)] (hb_one : IsOneUnconditional b) (y : Y) :
    ‖prereqEmbedCLM hb_one y‖ ≤ ‖y‖ := by
  have h1 := (tendsto_partSum_prereqEmbedCLM hb_one y).norm
  have h2 := (tendsto_proj_range_uncond b y).norm
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
  simpa [GeneralSchauderBasis.proj_apply] using
    norm_sum_prereqAvgVec_le hb_one (Finset.range N) (fun m ↦ b.coord m y)

theorem half_norm_le_norm_prereqEmbedCLM [IsFHC (prereqFamily b)] (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) (y : Y) :
    (1 / 2 : ℝ) * ‖y‖ ≤ ‖prereqEmbedCLM hb_one y‖ := by
  have h1 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * ‖b.proj (Finset.range N) y‖) atTop
      (𝓝 ((1 / 2 : ℝ) * ‖y‖)) :=
    ((tendsto_proj_range_uncond b y).norm).const_mul (1 / 2 : ℝ)
  have h2 := (tendsto_partSum_prereqEmbedCLM hb_one y).norm
  refine le_of_tendsto_of_tendsto h1 h2 (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
  simpa [GeneralSchauderBasis.proj_apply] using
    half_norm_sum_le_norm_sum_prereqAvgVec hb_norm hb_one (Finset.range N) (fun m ↦ b.coord m y)

private theorem cauchySeq_prereqRetractPartSum [IsFHC (prereqFamily b)] (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) (x : CombSpace (prereqFamily b)) :
    CauchySeq (fun N : ℕ ↦ ∑ m ∈ Finset.range N, (∑ i ∈ prereqBlock m, x i) • b m) := by
  let blockSum (m : ℕ) : ℝ := ∑ i ∈ prereqBlock m, x i
  let rSum (N : ℕ) : Y := ∑ m ∈ Finset.range N, blockSum m • b m
  let U (S : Finset ℕ) : Set ℕ := (S.biUnion prereqBlock : Finset ℕ)
  have hrSum_diff (M N : ℕ) (hMN : M ≤ N) :
      ‖rSum N - rSum M‖ ≤
        2 * ‖CombSpace.projCLM (prereqFamily b) (U (Finset.Ico M N))
          (prereqAvgProjCLM b x)‖ := by
    have hsub : rSum N - rSum M = ∑ m ∈ Finset.Ico M N, blockSum m • b m :=
      sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico (fun m ↦ blockSum m • b m) hMN).symm
    rw [hsub]
    have hhalf := half_norm_sum_le_norm_sum_prereqAvgVec hb_norm hb_one (Finset.Ico M N) blockSum
    rw [prereqRetractPart_eq (Finset.Ico M N) x] at hhalf
    linarith
  let z := prereqAvgProjCLM b x
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨E₀, hE₀⟩ := isExhMem_iff_forall_pos.mp z.isExhMem (ε / 2) (half_pos hε)
  let N₀ : ℕ := (E₀.image prereqBlockIdx).sup id + 1
  have htail (M N : ℕ) (hN₀ : N₀ ≤ M) (hMN : M ≤ N) : ‖rSum N - rSum M‖ < ε := by
    have hdisj : U (Finset.Ico M N) ⊆ (E₀ : Set ℕ)ᶜ := by
      intro k hk hkE₀
      obtain ⟨m, hmIco, hkBm⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hk)
      have hk_le : prereqBlockIdx k ≤ (E₀.image prereqBlockIdx).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ hkE₀)
      rw [prereqBlockIdx_eq_of_mem hkBm] at hk_le
      have hmM : M ≤ m := (Finset.mem_Ico.mp hmIco).1
      omega
    have hproj_lt : ‖CombSpace.projCLM (prereqFamily b) (U (Finset.Ico M N)) z‖ < ε / 2 := by
      have hle_e : combENorm (prereqFamily b)
          (CombSpace.projCLM (prereqFamily b) (U (Finset.Ico M N)) z) ≤
          combENorm (prereqFamily b) (coordProj (E₀ : Set ℕ)ᶜ z) := by
        rw [CombSpace.coe_projCLM]
        exact combENorm_mono_pointwise _ fun k ↦ by
          by_cases hk : k ∈ U (Finset.Ico M N)
          · rw [coordProj_apply_of_mem hk, coordProj_apply_of_mem (hdisj hk)]
          · simp [hk]
      have hlt_e := hle_e.trans_lt hE₀
      rw [← CombSpace.ofReal_norm] at hlt_e
      exact (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp hlt_e
    linarith [hrSum_diff M N hMN]
  refine ⟨N₀, fun M hM N hN ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total M N with hMN | hNM
  · rw [norm_sub_rev]; exact htail M N hM hMN
  · exact htail N M hN hNM

section CompleteY

variable [CompleteSpace Y]

/-- Left-inverse retraction $R : X_{\mathcal{F}(Y)} \toL[\mathbb{R}] Y$ sending
$x \mapsto \sum_{m=0}^\infty \left(\sum_{i \in B_m} x_i\right) b_m$, satisfying
$\|R(x)\|_Y \le 2 \|x\|_{\mathcal{F}(Y)}$ and $R \circ J = \mathrm{id}_Y$. -/
def prereqRetractCLM [IsFHC (prereqFamily b)] (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) :
    CombSpace (prereqFamily b) →L[ℝ] Y :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        (cauchySeq_tendsto_of_complete (cauchySeq_prereqRetractPartSum hb_norm hb_one x)).choose
      map_add' := fun x y ↦ tendsto_nhds_unique
        (cauchySeq_tendsto_of_complete
          (cauchySeq_prereqRetractPartSum hb_norm hb_one (x + y))).choose_spec <| by
          have hadd : (fun N ↦ ∑ m ∈ Finset.range N, (∑ i ∈ prereqBlock m, (x + y) i) • b m) =
              fun N ↦ (∑ m ∈ Finset.range N, (∑ i ∈ prereqBlock m, x i) • b m) +
                (∑ m ∈ Finset.range N, (∑ i ∈ prereqBlock m, y i) • b m) := by
            ext N; simp [Finset.sum_add_distrib, add_smul]
          rw [hadd]
          exact (cauchySeq_tendsto_of_complete
              (cauchySeq_prereqRetractPartSum hb_norm hb_one x)).choose_spec.add
            (cauchySeq_tendsto_of_complete
              (cauchySeq_prereqRetractPartSum hb_norm hb_one y)).choose_spec
      map_smul' := fun c x ↦ tendsto_nhds_unique
        (cauchySeq_tendsto_of_complete
          (cauchySeq_prereqRetractPartSum hb_norm hb_one (c • x))).choose_spec <| by
          have hsmul : (fun N ↦ ∑ m ∈ Finset.range N, (∑ i ∈ prereqBlock m, (c • x) i) • b m) =
              fun N ↦ c • ∑ m ∈ Finset.range N, (∑ i ∈ prereqBlock m, x i) • b m := by
            ext N; simp [← Finset.mul_sum, mul_smul, Finset.smul_sum]
          rw [hsmul]
          exact (cauchySeq_tendsto_of_complete
            (cauchySeq_prereqRetractPartSum hb_norm hb_one x)).choose_spec.const_smul c }
    2
    fun x ↦ by
      refine le_of_tendsto
        (cauchySeq_tendsto_of_complete
          (cauchySeq_prereqRetractPartSum hb_norm hb_one x)).choose_spec.norm
        (Filter.eventually_atTop.mpr ⟨0, fun N _ ↦ ?_⟩)
      have hhalf := half_norm_sum_le_norm_sum_prereqAvgVec hb_norm hb_one (Finset.range N)
        (fun m ↦ ∑ i ∈ prereqBlock m, x i)
      rw [prereqRetractPart_eq (Finset.range N) x] at hhalf
      have hproj_le : ‖CombSpace.projCLM (prereqFamily b)
            ((Finset.range N).biUnion prereqBlock : Finset ℕ)
            (prereqAvgProjCLM b x)‖ ≤ ‖x‖ := by
        calc ‖CombSpace.projCLM (prereqFamily b)
              ((Finset.range N).biUnion prereqBlock : Finset ℕ) (prereqAvgProjCLM b x)‖
            ≤ ‖prereqAvgProjCLM b x‖ :=
              CombSpace.norm_projCLM_apply_le _ _ _
          _ ≤ ‖prereqAvgProjCLM b‖ * ‖x‖ :=
              (prereqAvgProjCLM b).le_opNorm x
          _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (norm_prereqAvgProjCLM_le b)
              (norm_nonneg x)
          _ = ‖x‖ := one_mul _
      linarith

@[simp]
theorem prereqRetractCLM_prereqAvgVec [IsFHC (prereqFamily b)] (hb_norm : b.IsNormalized)
    (hb_one : IsOneUnconditional b) (m : ℕ) :
    prereqRetractCLM hb_norm hb_one (prereqAvgVec b m) = b m := by
  refine tendsto_nhds_unique
    (cauchySeq_tendsto_of_complete
      (cauchySeq_prereqRetractPartSum hb_norm hb_one (prereqAvgVec b m))).choose_spec ?_
  refine tendsto_atTop_of_eventually_const (i₀ := m + 1) fun N hN ↦ ?_
  rw [Finset.sum_eq_single m]
  · have hsum1 : ∑ i ∈ prereqBlock m, prereqAvgVec b m i = 1 := by
      have hc : ∑ i ∈ prereqBlock m, prereqAvgVec b m i =
          ∑ _i ∈ prereqBlock m, ((2 ^ (m + 2) : ℝ))⁻¹ :=
        Finset.sum_congr rfl fun i hi ↦ by simp [prereqAvgVec_apply, hi]
      rw [hc, Finset.sum_const, card_prereqBlock, nsmul_eq_mul]
      push_cast; exact mul_inv_cancel₀ (by positivity)
    rw [hsum1, one_smul]
  · intro j _ hjm
    have hsum0 : ∑ i ∈ prereqBlock j, prereqAvgVec b m i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hinot : i ∉ prereqBlock m := by
          rw [mem_prereqBlock_iff_prereqBlockIdx_eq, prereqBlockIdx_eq_of_mem hi]; exact hjm
        simp [prereqAvgVec_apply, hinot]
    rw [hsum0, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega : m < N)) hnot

@[simp]
theorem prereqRetractCLM_comp_prereqEmbedCLM [IsFHC (prereqFamily b)]
    (hb_norm : b.IsNormalized) (hb_one : IsOneUnconditional b) :
    (prereqRetractCLM hb_norm hb_one).comp (prereqEmbedCLM hb_one) =
      ContinuousLinearMap.id ℝ Y := by
  ext y
  have h1 := ((prereqRetractCLM hb_norm hb_one).continuous.tendsto
    (prereqEmbedCLM hb_one y)).comp (tendsto_partSum_prereqEmbedCLM hb_one y)
  have h2 : Tendsto (fun N : ℕ ↦ b.proj (Finset.range N) y) atTop (𝓝 y) :=
    tendsto_proj_range_uncond b y
  have h1' : Tendsto (fun N : ℕ ↦ b.proj (Finset.range N) y) atTop
      (𝓝 (prereqRetractCLM hb_norm hb_one (prereqEmbedCLM hb_one y))) := by
    refine h1.congr fun N ↦ ?_
    change prereqRetractCLM hb_norm hb_one
      (∑ m ∈ Finset.range N, b.coord m y • prereqAvgVec b m) = _
    rw [map_sum, GeneralSchauderBasis.proj_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [map_smul, prereqRetractCLM_prereqAvgVec]
  simpa using tendsto_nhds_unique h1' h2

/-- **Theorem 4.13 (`\label{prere}`, `ZOO-fin.tex:684–718`)**: for any Banach space $Y$ with a
normalized $1$-unconditional basis `b`, $Y$ is isomorphic to a complemented subspace of
$X_{\mathcal{F}(Y)}$. -/
theorem isComplementedSubspaceIso_prereqFamily [IsFHC (prereqFamily b)]
    (hb_norm : b.IsNormalized) (hb_one : IsOneUnconditional b) :
    ContinuousLinearMap.IsComplementedSubspaceIso ℝ Y (CombSpace (prereqFamily b)) :=
  ContinuousLinearMap.isComplementedSubspaceIso_iff.mpr
    ⟨prereqEmbedCLM hb_one, prereqRetractCLM hb_norm hb_one,
      prereqRetractCLM_comp_prereqEmbedCLM hb_norm hb_one⟩

end CompleteY

end Theorem413

end Papers.arxiv_2404_01733
