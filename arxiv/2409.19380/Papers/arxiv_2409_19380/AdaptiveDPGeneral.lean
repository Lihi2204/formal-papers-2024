module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Bernal, Jim Lawrence, Gunay Dogan,
   Charles Hagwood, "On Computing Elastic Shape Distances between Curves in d-dimensional
   Space", arXiv:2409.19380, https://arxiv.org/abs/2409.19380, DOI:
   https://doi.org/10.6028/NIST.TN.2164. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19380.DynamicProgramming

/-!
# General-Grid Multiresolution Adapting-Strip Dynamic Programming (`adapt-DP`)

Extension of Algorithm `adapt-DP` from dyadic grids `N = M = 2^n + 1` to arbitrary partition sizes
`N, M ≥ 2`, preserving exact Euclidean Voronoi cell partitioning, `O(N + M)` adapting-strip work
bounds, strip optimality, boundary/monotonicity invariants, and exact diagonal self-alignment under
standard Lean axioms:

1. **General multiresolution index embeddings (`genNumLevels`, `genGridFinset`, `genGridEmb`)**:
   level-`r` index subsets `{⌊m (N - 1) / 2^r⌋ | 0 ≤ m ≤ 2^r}` covering `{0, N - 1}` (and an
   interior index whenever `3 ≤ N` and `1 ≤ r`), recovering all of `Fin N` once `N - 1 ≤ 2^r`,
   and satisfying the geometric-series bound `∑_{r=1}^{L} (genGridSize N r + genGridSize M r) =
   O(N + M)`.
2. **General Voronoi bins and adapting strips (`genBoundary`, `genVoronoiBin`, `genIntersectedBins`,
   `genAdaptingStrip`)**: exact Euclidean Voronoi characterization on `[0, 1]^2`, linear-time bin
   bound `≤ 4 * 2^r`, strip validity `IsValidGridSet`, and `O((lstrp + 1) * 2^r)` strip size.
3. **General-grid `adapt-DP` (`adaptDPLoopGen`, `adaptDPGen`) and diagonal recovery**: boundary and
   strict-monotonicity guarantees, final-strip `ω`-admissible optimality, and exact diagonal
   self-alignment `adaptDPGen_self` for all `1 ≤ ω` and `lstrp : ℕ`.

## Main declarations

* `genNumLevels`, `genGridFinset`, `genGridSize`, `genGridEmb`, `genGridFinset_eq_univ_of_le_pow`
* `genBoundary`, `genIntervalBin`, `genVoronoiBin`, `mem_genVoronoiBin_iff_nearest`,
  `iUnion_genVoronoiBin_eq_unitSquare`
* `genIntersectedBins`, `card_genIntersectedBins_linear_le`, `genAdaptingStrip`,
  `mem_genAdaptingStrip`, `isValidGridSet_genAdaptingStrip`, `card_genAdaptingStrip_le`,
  `card_genAdaptingStrip_intersectedBins_le`, `sum_genGridSize_range_le`
* `AdaptDPGenState`, `adaptDPStepGen`, `adaptDPStepGen_eq`, `adaptDPLoopGen`,
  `adaptDPLoopGen_eq_zero`, `adaptDPLoopGen_eq_succ`, `adaptDPGen`,
  `adaptDPLoopGen_optimal_on_finalStrip`, `adaptDPGen_zero`, `adaptDPGen_last`,
  `adaptDPGen_strictMono`, `adaptDPGen_mem_Icc`, `adaptDPGen_self`,
  `discrDiffeoEnergy_adaptDPGen_self`

## Source correspondence

* `paperesdistd.tex` (arXiv:2409.19380v1):
  - Section 2, lines 432–437 and 441–555: general-`(N, M)` extension of Algorithm `adapt-DP`
    with `O(N + M)` multiresolution adapting-strip complexity.

## Formalization Notes

None.
-/

public section

open Set

namespace Papers.arxiv_2409_19380

/-! ### 1. General-Grid Multiresolution Index Embeddings -/

/-- Number of multiresolution levels `max 1 (max ⌈log₂(N - 1)⌉ ⌈log₂(M - 1)⌉)` ensuring
`N - 1 ≤ 2^L` and `M - 1 ≤ 2^L` for arbitrary `N, M ≥ 2`. -/
@[expose] def genNumLevels (N M : ℕ) : ℕ :=
  max 1 (max (Nat.clog 2 (N - 1)) (Nat.clog 2 (M - 1)))

/-- `1 ≤ genNumLevels N M` for all `N, M : ℕ`. -/
theorem one_le_genNumLevels (N M : ℕ) : 1 ≤ genNumLevels N M :=
  le_max_left _ _

/-- Upper power-of-two coverage `N - 1 ≤ 2 ^ genNumLevels N M`. -/
theorem sub_one_le_two_pow_genNumLevels_left (N M : ℕ) :
    N - 1 ≤ 2 ^ genNumLevels N M := by
  have h1 : N - 1 ≤ 2 ^ Nat.clog 2 (N - 1) := Nat.le_pow_clog (by decide) _
  have h2 : Nat.clog 2 (N - 1) ≤ genNumLevels N M :=
    (le_max_left _ _).trans (le_max_right _ _)
  exact h1.trans (Nat.pow_le_pow_right (by decide) h2)

/-- Upper power-of-two coverage `M - 1 ≤ 2 ^ genNumLevels N M`. -/
theorem sub_one_le_two_pow_genNumLevels_right (N M : ℕ) :
    M - 1 ≤ 2 ^ genNumLevels N M := by
  have h1 : M - 1 ≤ 2 ^ Nat.clog 2 (M - 1) := Nat.le_pow_clog (by decide) _
  have h2 : Nat.clog 2 (M - 1) ≤ genNumLevels N M :=
    (le_max_right _ _).trans (le_max_right _ _)
  exact h1.trans (Nat.pow_le_pow_right (by decide) h2)

/-- Linear bound `2 ^ genNumLevels N M ≤ 2 * (N + M)` for all `N, M ≥ 2`. -/
theorem two_pow_genNumLevels_le {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    2 ^ genNumLevels N M ≤ 2 * (N + M) := by
  have hclog2 : ∀ k : ℕ, 2 ≤ k → 2 ^ Nat.clog 2 k ≤ 2 * k - 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk2 : k = 2
      · subst hk2; decide
      · have hlt : 1 < k := by omega
        rw [Nat.clog_of_one_lt (by decide) hlt, pow_succ]
        have hk_sub : (k + 2 - 1) / 2 < k := by omega
        have hk_ge2 : 2 ≤ (k + 2 - 1) / 2 := by omega
        have hrec := ih ((k + 2 - 1) / 2) hk_sub hk_ge2
        omega
  have hclog : ∀ k : ℕ, 1 ≤ k → 2 ^ Nat.clog 2 k ≤ 2 * k := fun k hk ↦ by
    by_cases hk1 : k = 1
    · subst hk1; simp
    · exact (hclog2 k (by omega)).trans (by omega)
  have hN1 : 2 ^ Nat.clog 2 (N - 1) ≤ 2 * (N - 1) := hclog (N - 1) (by omega)
  have hM1 : 2 ^ Nat.clog 2 (M - 1) ≤ 2 * (M - 1) := hclog (M - 1) (by omega)
  unfold genNumLevels
  rcases le_total (Nat.clog 2 (N - 1)) (Nat.clog 2 (M - 1)) with hNM | hMN
  · rw [max_eq_right hNM]
    rcases le_total 1 (Nat.clog 2 (M - 1)) with h1M | h1M
    · rw [max_eq_right h1M]; omega
    · rw [max_eq_left h1M]; simp; omega
  · rw [max_eq_left hMN]
    rcases le_total 1 (Nat.clog 2 (N - 1)) with h1N | h1N
    · rw [max_eq_right h1N]; omega
    · rw [max_eq_left h1N]; simp; omega

/-- Level-`r` coarse grid index subset `{⌊m (N - 1) / 2^r⌋ | 0 ≤ m ≤ 2^r}` of `Fin N`. -/
@[expose] def genGridFinset (N : ℕ) (hN : 2 ≤ N) (r : ℕ) : Finset (Fin N) :=
  Finset.univ.image fun m : Fin (2 ^ r + 1) ↦
    ⟨(m.1 * (N - 1)) / 2 ^ r, by
      have hm : m.1 ≤ 2 ^ r := Nat.lt_succ_iff.mp m.2
      have hdiv : (m.1 * (N - 1)) / 2 ^ r ≤ N - 1 :=
        Nat.div_le_of_le_mul (Nat.mul_le_mul_right (N - 1) hm)
      omega⟩

/-- Origin `0` belongs to `genGridFinset N hN r`. -/
theorem zero_mem_genGridFinset {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    (⟨0, by omega⟩ : Fin N) ∈ genGridFinset N hN r := by
  refine Finset.mem_image.mpr ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _, Fin.ext ?_⟩
  simp

/-- Terminal node `N - 1` belongs to `genGridFinset N hN r`. -/
theorem last_mem_genGridFinset {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    (⟨N - 1, by omega⟩ : Fin N) ∈ genGridFinset N hN r := by
  refine Finset.mem_image.mpr ⟨⟨2 ^ r, Nat.lt_succ_self _⟩, Finset.mem_univ _, Fin.ext ?_⟩
  simp

/-- Cardinality of `genGridFinset N hN r`. -/
@[expose] def genGridSize (N : ℕ) (hN : 2 ≤ N) (r : ℕ) : ℕ :=
  (genGridFinset N hN r).card

/-- Upper bound `genGridSize N hN r ≤ 2 ^ r + 1`. -/
theorem genGridSize_le {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    genGridSize N hN r ≤ 2 ^ r + 1 := by
  unfold genGridSize genGridFinset
  refine Finset.card_image_le.trans ?_
  simp

/-- Lower bound `2 ≤ genGridSize N hN r`. -/
theorem two_le_genGridSize {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    2 ≤ genGridSize N hN r := by
  have hsub : {⟨0, by omega⟩, ⟨N - 1, by omega⟩} ⊆ genGridFinset N hN r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact zero_mem_genGridFinset hN r
    · exact last_mem_genGridFinset hN r
  have hne : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega
  have hc : ({⟨0, by omega⟩, ⟨N - 1, by omega⟩} : Finset (Fin N)).card = 2 :=
    Finset.card_pair hne
  rw [← hc]
  exact Finset.card_le_card hsub

/-- When `3 ≤ N` and `1 ≤ r`, `genGridSize N hN r ≥ 3` (since `⌊(N - 1)/2⌋` is a strict interior
grid index). -/
theorem three_le_genGridSize {N : ℕ} (hN : 3 ≤ N) {r : ℕ} (hr : 1 ≤ r) :
    3 ≤ genGridSize N (by omega : 2 ≤ N) r := by
  have h2pow : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have hm_lt : 2 ^ (r - 1) < 2 ^ r + 1 := by
    have : 0 < 2 ^ (r - 1) := Nat.two_pow_pos _
    omega
  let mid : Fin N := ⟨(N - 1) / 2, by omega⟩
  have hmid_mem : mid ∈ genGridFinset N (by omega : 2 ≤ N) r := by
    refine Finset.mem_image.mpr ⟨⟨2 ^ (r - 1), hm_lt⟩, Finset.mem_univ _, Fin.ext ?_⟩
    change (2 ^ (r - 1) * (N - 1)) / 2 ^ r = (N - 1) / 2
    rw [h2pow, mul_comm 2 (2 ^ (r - 1)), Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]
  have hsub : {⟨0, by omega⟩, mid, ⟨N - 1, by omega⟩} ⊆ genGridFinset N (by omega : 2 ≤ N) r := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact zero_mem_genGridFinset (by omega) r
    · exact hmid_mem
    · exact last_mem_genGridFinset (by omega) r
  have h12 : (⟨0, by omega⟩ : Fin N) ≠ mid := by
    intro h; have hv := congrArg Fin.val h; dsimp [mid] at hv; omega
  have h13 : (⟨0, by omega⟩ : Fin N) ≠ ⟨N - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have h23 : mid ≠ ⟨N - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp [mid] at hv; omega
  have hc : ({⟨0, by omega⟩, mid, ⟨N - 1, by omega⟩} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  rw [← hc]
  exact Finset.card_le_card hsub

/-- Full coverage: once `N - 1 ≤ 2 ^ r`, `genGridFinset N hN r` equals `Finset.univ`. -/
theorem genGridFinset_eq_univ_of_le_pow {N : ℕ} (hN : 2 ≤ N) {r : ℕ} (hr : N - 1 ≤ 2 ^ r) :
    genGridFinset N hN r = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  intro k
  have hNm1 : 0 < N - 1 := by omega
  let m : ℕ := (k.1 * 2 ^ r + (N - 2)) / (N - 1)
  have hm_lt : m < 2 ^ r + 1 := by
    refine Nat.div_lt_of_lt_mul ?_
    have hk_le : k.1 ≤ N - 1 := by omega
    have hmul : k.1 * 2 ^ r ≤ (N - 1) * 2 ^ r := Nat.mul_le_mul_right _ hk_le
    have hexp : (N - 1) * (2 ^ r + 1) = (N - 1) * 2 ^ r + (N - 1) := by ring
    omega
  have hm_le : m ≤ 2 ^ r := Nat.lt_succ_iff.mp hm_lt
  have hlo : k.1 * 2 ^ r ≤ m * (N - 1) := by
    have hmod := Nat.div_add_mod (k.1 * 2 ^ r + (N - 2)) (N - 1)
    have hlt := Nat.mod_lt (k.1 * 2 ^ r + (N - 2)) hNm1
    change (N - 1) * m + (k.1 * 2 ^ r + (N - 2)) % (N - 1) = k.1 * 2 ^ r + (N - 2) at hmod
    rw [mul_comm] at hmod
    omega
  have hhi : m * (N - 1) < (k.1 + 1) * 2 ^ r := by
    have h1 : m * (N - 1) ≤ k.1 * 2 ^ r + (N - 2) := Nat.div_mul_le_self _ _
    have hexp : (k.1 + 1) * 2 ^ r = k.1 * 2 ^ r + 2 ^ r := by ring
    omega
  have hdiv : (m * (N - 1)) / 2 ^ r = k.1 := by
    have hpos : 0 < 2 ^ r := Nat.two_pow_pos r
    refine le_antisymm ?_ ?_
    · exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by linarith))
    · exact Nat.le_div_iff_mul_le hpos |>.mpr hlo
  exact Finset.mem_image.mpr ⟨⟨m, Nat.lt_succ_of_le hm_le⟩, Finset.mem_univ _, Fin.ext hdiv⟩

/-- Order embedding `Fin (genGridSize N hN r) ↪o Fin N` enumerating `genGridFinset N hN r` in
strictly increasing order. -/
@[expose] noncomputable def genGridEmb {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    Fin (genGridSize N hN r) ↪o Fin N :=
  (genGridFinset N hN r).orderEmbOfFin rfl

/-- Strict monotonicity of `genGridEmb hN r`. -/
theorem genGridEmb_strictMono {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    StrictMono (genGridEmb hN r) :=
  (genGridEmb hN r).strictMono

/-- Every image of `genGridEmb hN r` belongs to `genGridFinset N hN r`. -/
theorem genGridEmb_mem {N : ℕ} (hN : 2 ≤ N) (r : ℕ) (m : Fin (genGridSize N hN r)) :
    genGridEmb hN r m ∈ genGridFinset N hN r :=
  Finset.orderEmbOfFin_mem (genGridFinset N hN r) rfl m

/-- Every element of `genGridFinset N hN r` lies in the range of `genGridEmb hN r`. -/
theorem mem_range_genGridEmb {N : ℕ} (hN : 2 ≤ N) (r : ℕ) {x : Fin N}
    (hx : x ∈ genGridFinset N hN r) :
    ∃ m : Fin (genGridSize N hN r), genGridEmb hN r m = x := by
  have hrange : Set.range (genGridEmb hN r) = (genGridFinset N hN r : Set (Fin N)) :=
    Finset.range_orderEmbOfFin (genGridFinset N hN r) rfl
  rw [← Finset.mem_coe, ← hrange] at hx
  exact hx

/-- Initial endpoint alignment `genGridEmb hN r ⟨0, _⟩ = ⟨0, _⟩`. -/
@[simp, grind =]
theorem genGridEmb_zero {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    genGridEmb hN r ⟨0, by have := two_le_genGridSize hN r; omega⟩ = ⟨0, by omega⟩ := by
  obtain ⟨m, hm⟩ := mem_range_genGridEmb hN r (zero_mem_genGridFinset hN r)
  have hle : genGridEmb hN r ⟨0, by have := two_le_genGridSize hN r; omega⟩ ≤
      genGridEmb hN r m :=
    (genGridEmb_strictMono hN r).monotone (Fin.le_def.mpr (Nat.zero_le m.1))
  rw [hm] at hle
  exact Fin.ext (Nat.eq_zero_of_le_zero hle)

/-- Terminal endpoint alignment `genGridEmb hN r ⟨genGridSize N hN r - 1, _⟩ = ⟨N - 1, _⟩`. -/
@[simp, grind =]
theorem genGridEmb_last {N : ℕ} (hN : 2 ≤ N) (r : ℕ) :
    genGridEmb hN r ⟨genGridSize N hN r - 1, by have := two_le_genGridSize hN r; omega⟩ =
      ⟨N - 1, by omega⟩ := by
  obtain ⟨m, hm⟩ := mem_range_genGridEmb hN r (last_mem_genGridFinset hN r)
  have hm_le : m.1 ≤ genGridSize N hN r - 1 := Nat.le_pred_of_lt m.2
  have hle : genGridEmb hN r m ≤
      genGridEmb hN r ⟨genGridSize N hN r - 1, by have := two_le_genGridSize hN r; omega⟩ :=
    (genGridEmb_strictMono hN r).monotone (Fin.le_def.mpr hm_le)
  rw [hm] at hle
  have hle' : N - 1 ≤ (genGridEmb hN r ⟨genGridSize N hN r - 1, by
      have := two_le_genGridSize hN r; omega⟩).1 := hle
  have htop : (genGridEmb hN r ⟨genGridSize N hN r - 1, by
      have := two_le_genGridSize hN r; omega⟩).1 ≤ N - 1 :=
    Nat.le_pred_of_lt (genGridEmb hN r _).2
  exact Fin.ext (le_antisymm htop hle')

/-- Geometric-series bound across levels `1 .. genNumLevels N M`:
`∑ r ∈ Icc 1 (genNumLevels N M), (genGridSize N hN r + genGridSize M hM r) ≤ 12 * (N + M)`. -/
theorem sum_genGridSize_range_le {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ∑ r ∈ Finset.Icc 1 (genNumLevels N M),
        (genGridSize N hN r + genGridSize M hM r) ≤
      12 * (N + M) := by
  let L := genNumLevels N M
  have hterm : ∀ r ∈ Finset.Icc 1 L,
      genGridSize N hN r + genGridSize M hM r ≤ 2 * (2 ^ r + 1) := fun r _ ↦ by
    have := genGridSize_le hN r
    have := genGridSize_le hM r
    omega
  have hsum1 : ∑ r ∈ Finset.Icc 1 L, (genGridSize N hN r + genGridSize M hM r) ≤
      ∑ r ∈ Finset.Icc 1 L, (2 * 2 ^ r + 2) :=
    Finset.sum_le_sum fun r hr ↦ by have := hterm r hr; omega
  have h2pow : ∑ r ∈ Finset.Icc 1 L, 2 ^ r ≤ 2 ^ (L + 1) := by
    induction L with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hpow : 2 ^ (k + 1 + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
      omega
  have hL_le : L ≤ 2 ^ L := Nat.lt_two_pow_self.le
  have hcard : (Finset.Icc 1 L).card = L := by rw [Nat.card_Icc]; omega
  have hp := two_pow_genNumLevels_le hN hM
  calc
    ∑ r ∈ Finset.Icc 1 L, (genGridSize N hN r + genGridSize M hM r)
      ≤ ∑ r ∈ Finset.Icc 1 L, (2 * 2 ^ r + 2) := hsum1
    _ = 2 * (∑ r ∈ Finset.Icc 1 L, 2 ^ r) + 2 * L := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hcard, smul_eq_mul]
      ring
    _ ≤ 2 * 2 ^ (L + 1) + 2 * 2 ^ L := by omega
    _ = 6 * 2 ^ L := by ring_nf
    _ ≤ 6 * (2 * (N + M)) := Nat.mul_le_mul_left 6 hp
    _ = 12 * (N + M) := by ring

/-! ### 2. General Voronoi Cells, Intersected Bins, and Adapting Strips -/

/-- Interior Voronoi cell boundaries `r'_m = (t_{I(m)} + t_{I(m+1)}) / 2` for `genGridEmb hN r`. -/
@[expose] noncomputable def genBoundary {N : ℕ} (hN : 2 ≤ N) (r : ℕ)
    (P : UnitPartition N) (m : ℕ) : ℝ :=
  if m = 0 then 0
  else if hm : m + 2 < genGridSize N hN r then
    (P.pts (genGridEmb hN r ⟨m, by omega⟩) +
      P.pts (genGridEmb hN r ⟨m + 1, by omega⟩)) / 2
  else 1

/-- Initial boundary value `genBoundary hN r P 0 = 0`. -/
@[simp, grind =]
theorem genBoundary_zero {N : ℕ} (hN : 2 ≤ N) (r : ℕ) (P : UnitPartition N) :
    genBoundary hN r P 0 = 0 :=
  (by simp [genBoundary] : genBoundary hN r P 0 = 0)

/-- Terminal boundary value `genBoundary hN r P (genGridSize N hN r - 2) = 1` when `3 ≤ N` and
`1 ≤ r`. -/
@[simp, grind =]
theorem genBoundary_last {N : ℕ} (hN : 3 ≤ N) {r : ℕ} (hr : 1 ≤ r) (P : UnitPartition N) :
    genBoundary (by omega : 2 ≤ N) r P (genGridSize N (by omega : 2 ≤ N) r - 2) = 1 := by
  have h3 := three_le_genGridSize hN hr
  rw [genBoundary, ite_eq_right (by omega), dite_eq_right (by omega)]

/-- Strict ordering `r'_{m-1} < t_{I(m)} < r'_m` around interior coarse nodes `1 ≤ m ≤ NI - 2`. -/
theorem genBoundary_lt_node_lt {N : ℕ} (hN : 3 ≤ N) {r : ℕ} (_hr : 1 ≤ r)
    (P : UnitPartition N) (m : Fin (genGridSize N (by omega : 2 ≤ N) r))
    (hm0 : 0 < m.1) (hmL : m.1 < genGridSize N (by omega : 2 ≤ N) r - 1) :
    genBoundary (by omega : 2 ≤ N) r P (m.1 - 1) < P.pts (genGridEmb (by omega : 2 ≤ N) r m) ∧
      P.pts (genGridEmb (by omega : 2 ≤ N) r m) < genBoundary (by omega : 2 ≤ N) r P m.1 := by
  have hm_sub : m.1 - 1 + 2 < genGridSize N (by omega) r := by omega
  have hm_eq : (⟨m.1 - 1 + 1, by omega⟩ : Fin (genGridSize N (by omega) r)) = m :=
    Fin.ext (by change m.1 - 1 + 1 = m.1; omega)
  have h_left : genBoundary (by omega) r P (m.1 - 1) < P.pts (genGridEmb (by omega) r m) := by
    by_cases h1 : m.1 - 1 = 0
    · rw [genBoundary, ite_eq_left h1, ← P.pts_zero]
      refine P.strictMono ?_
      rw [← genGridEmb_zero (by omega) r]
      exact genGridEmb_strictMono (by omega) r (Fin.lt_def.mpr (by dsimp; omega))
    · rw [genBoundary, ite_eq_right h1, dite_eq_left hm_sub, hm_eq]
      have hlt := P.strictMono (genGridEmb_strictMono (by omega) r
        (Fin.lt_def.mpr (by dsimp; omega) : (⟨m.1 - 1, by omega⟩ : Fin _) < m))
      linarith
  have h_right : P.pts (genGridEmb (by omega) r m) < genBoundary (by omega) r P m.1 := by
    have hm0' : m.1 ≠ 0 := by omega
    by_cases hm_succ : m.1 + 2 < genGridSize N (by omega) r
    · rw [genBoundary, ite_eq_right hm0', dite_eq_left hm_succ]
      have hlt := P.strictMono (genGridEmb_strictMono (by omega) r
        (Fin.lt_def.mpr (by dsimp; omega) : m < (⟨m.1 + 1, by omega⟩ : Fin _)))
      linarith
    · rw [genBoundary, ite_eq_right hm0', dite_eq_right hm_succ, ← P.pts_last]
      refine P.strictMono ?_
      rw [← genGridEmb_last (by omega) r]
      exact genGridEmb_strictMono (by omega) r (Fin.lt_def.mpr (by dsimp; omega))
  exact ⟨h_left, h_right⟩

/-- Strict monotonicity of `m ↦ genBoundary _ r P m` on `0 ≤ m ≤ genGridSize N _ r - 2`. -/
theorem genBoundary_strictMono {N : ℕ} (hN : 3 ≤ N) {r : ℕ} (hr : 1 ≤ r)
    (P : UnitPartition N) {m₁ m₂ : ℕ} (hm : m₁ < m₂)
    (hm2 : m₂ ≤ genGridSize N (by omega : 2 ≤ N) r - 2) :
    genBoundary (by omega : 2 ≤ N) r P m₁ < genBoundary (by omega : 2 ≤ N) r P m₂ := by
  have h3 := three_le_genGridSize hN hr
  suffices hstep : ∀ k : ℕ, k + 1 ≤ genGridSize N (by omega) r - 2 →
      genBoundary (by omega) r P k < genBoundary (by omega) r P (k + 1) by
    have hadd : ∀ d : ℕ, m₁ + d + 1 ≤ genGridSize N (by omega) r - 2 →
        genBoundary (by omega) r P m₁ < genBoundary (by omega) r P (m₁ + d + 1) := by
      intro d
      induction d with
      | zero => exact hstep m₁
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (hstep (m₁ + d + 1) hd)
    obtain ⟨d, rfl⟩ : ∃ d, m₂ = m₁ + d + 1 := ⟨m₂ - m₁ - 1, by omega⟩
    exact hadd d hm2
  intro k hk
  have hk_lt : k + 1 < genGridSize N (by omega) r - 1 := by omega
  have hlt_ds : k + 1 < genGridSize N (by omega) r := by omega
  have hnd := genBoundary_lt_node_lt hN hr P ⟨k + 1, hlt_ds⟩ (by dsimp; omega) hk_lt
  exact hnd.1.trans hnd.2

/-- 1D closed Voronoi interval `[r'_{m-1}, r'_m]` (`1 ≤ m ≤ genGridSize N hN r - 2`). -/
@[expose] noncomputable def genIntervalBin {N : ℕ} (hN : 2 ≤ N) (r : ℕ)
    (P : UnitPartition N) (m : ℕ) : Set ℝ :=
  Icc (genBoundary hN r P (m - 1)) (genBoundary hN r P m)

/-- 2D Voronoi cell bin `B(m', n') = [r'_{m'-1}, r'_{m'}] × [s'_{n'-1}, s'_{n'}]` for interior
coarse indices. -/
@[expose] noncomputable def genVoronoiBin {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (r : ℕ)
    (P₁ : UnitPartition N) (P₂ : UnitPartition M) (m' n' : ℕ) : Set (ℝ × ℝ) :=
  genIntervalBin hN r P₁ m' ×ˢ genIntervalBin hM r P₂ n'

/-- Exact 1D Voronoi cell equivalence for `genIntervalBin`. -/
theorem mem_genIntervalBin_iff_nearest {N : ℕ} (hN : 3 ≤ N) {r : ℕ} (hr : 1 ≤ r)
    (P : UnitPartition N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    {m' : ℕ} (hm1 : 1 ≤ m') (hm2 : m' ≤ genGridSize N (by omega : 2 ≤ N) r - 2) :
    x ∈ genIntervalBin (by omega : 2 ≤ N) r P m' ↔
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ genGridSize N (by omega : 2 ≤ N) r - 2),
        |x - P.pts (genGridEmb (by omega : 2 ≤ N) r ⟨m', by omega⟩)| ≤
          |x - P.pts (genGridEmb (by omega : 2 ≤ N) r ⟨k, by omega⟩)| := by
  have h3 := three_le_genGridSize hN hr
  have hmid : ∀ a b : ℝ, a < b → (|x - a| ≤ |x - b| ↔ x ≤ (a + b) / 2) := by
    intro a b hab
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    constructor <;> intro h <;> nlinarith
  have hmid_rev : ∀ a b : ℝ, a < b → (|x - b| ≤ |x - a| ↔ (a + b) / 2 ≤ x) := by
    intro a b hab
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    constructor <;> intro h <;> nlinarith
  have hL_iff : genBoundary (by omega) r P (m' - 1) ≤ x ↔
      ∀ (k : ℕ) (hk1 : 1 ≤ k) (hklt : k < m'),
        |x - P.pts (genGridEmb (by omega) r ⟨m', by omega⟩)| ≤
          |x - P.pts (genGridEmb (by omega) r ⟨k, by omega⟩)| := by
    by_cases hm_eq : m' = 1
    · subst hm_eq
      simp only [Nat.sub_self, genBoundary_zero, hx.1, true_iff]
      intro k hk1 hklt; omega
    · have hsub : m' - 1 ≠ 0 := by omega
      have hsub_lt : m' - 1 + 2 < genGridSize N (by omega) r := by omega
      have heq_m : (⟨m' - 1 + 1, by omega⟩ : Fin (genGridSize N (by omega) r)) =
          ⟨m', by omega⟩ :=
        Fin.ext (by change m' - 1 + 1 = m'; omega)
      have hlt_ab : P.pts (genGridEmb (by omega) r ⟨m' - 1, by omega⟩) <
          P.pts (genGridEmb (by omega) r ⟨m', by omega⟩) :=
        P.strictMono (genGridEmb_strictMono (by omega) r
          (Fin.lt_def.mpr (by change m' - 1 < m'; omega)))
      have hbd_eq : genBoundary (by omega) r P (m' - 1) =
          (P.pts (genGridEmb (by omega) r ⟨m' - 1, by omega⟩) +
            P.pts (genGridEmb (by omega) r ⟨m', by omega⟩)) / 2 := by
        rw [genBoundary, ite_eq_right hsub, dite_eq_left hsub_lt, heq_m]
      rw [hbd_eq]
      constructor
      · intro hle k hk1 hklt
        have hk_le : P.pts (genGridEmb (by omega) r ⟨k, by omega⟩) ≤
            P.pts (genGridEmb (by omega) r ⟨m' - 1, by omega⟩) :=
          (P.strictMono.comp (genGridEmb_strictMono (by omega) r)).monotone
            (Fin.le_def.mpr (by change k ≤ m' - 1; omega))
        have hlt_km := hk_le.trans_lt hlt_ab
        rw [hmid_rev _ _ hlt_km]
        linarith
      · intro hall
        have hprev := hall (m' - 1) (by omega) (by omega)
        rwa [hmid_rev _ _ hlt_ab] at hprev
  have hR_iff : x ≤ genBoundary (by omega) r P m' ↔
      ∀ (k : ℕ) (hkgt : m' < k) (hk2 : k ≤ genGridSize N (by omega) r - 2),
        |x - P.pts (genGridEmb (by omega) r ⟨m', by omega⟩)| ≤
          |x - P.pts (genGridEmb (by omega) r ⟨k, by omega⟩)| := by
    by_cases hm_eq : m' = genGridSize N (by omega) r - 2
    · have hb : genBoundary (by omega) r P m' = 1 := by
        rw [hm_eq]
        exact genBoundary_last hN hr P
      rw [hb]
      simp only [hx.2, true_iff]
      intro k hkgt hk2; omega
    · have hm_ne0 : m' ≠ 0 := by omega
      have hm_succ : m' + 2 < genGridSize N (by omega) r := by omega
      have hm_succ1 : m' + 1 < genGridSize N (by omega) r := by omega
      have hlt_ab : P.pts (genGridEmb (by omega) r ⟨m', by omega⟩) <
          P.pts (genGridEmb (by omega) r ⟨m' + 1, hm_succ1⟩) :=
        P.strictMono (genGridEmb_strictMono (by omega) r
          (Fin.lt_def.mpr (by change m' < m' + 1; omega)))
      have hbd_eq : genBoundary (by omega) r P m' =
          (P.pts (genGridEmb (by omega) r ⟨m', by omega⟩) +
            P.pts (genGridEmb (by omega) r ⟨m' + 1, hm_succ1⟩)) / 2 := by
        rw [genBoundary, ite_eq_right hm_ne0, dite_eq_left hm_succ]
      rw [hbd_eq]
      constructor
      · intro hle k hk_gt hk_ub
        have hk_ge : P.pts (genGridEmb (by omega) r ⟨m' + 1, hm_succ1⟩) ≤
            P.pts (genGridEmb (by omega) r ⟨k, by omega⟩) :=
          (P.strictMono.comp (genGridEmb_strictMono (by omega) r)).monotone
            (Fin.le_def.mpr (by change m' + 1 ≤ k; omega))
        have hlt_mk := hlt_ab.trans_le hk_ge
        rw [hmid _ _ hlt_mk]
        linarith
      · intro hall
        have hnext := hall (m' + 1) (by omega) (by omega)
        rwa [hmid _ _ hlt_ab] at hnext
  constructor
  · intro ⟨h1, h2⟩ k hk1 hk2
    rcases lt_trichotomy k m' with hlt | rfl | hgt
    · exact hL_iff.mp h1 k hk1 hlt
    · exact le_rfl
    · exact hR_iff.mp h2 k hgt hk2
  · intro hall
    exact ⟨hL_iff.mpr fun k hk1 hklt ↦ hall k hk1 (by omega),
      hR_iff.mpr fun k hkgt hk2 ↦ hall k (by omega) hk2⟩

/-- Exact 2D Euclidean Voronoi cell characterization of `genVoronoiBin`. -/
theorem mem_genVoronoiBin_iff_nearest {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {r : ℕ} (hr : 1 ≤ r) (P₁ : UnitPartition N) (P₂ : UnitPartition M) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    {m' n' : ℕ} (hm1 : 1 ≤ m') (hm2 : m' ≤ genGridSize N (by omega : 2 ≤ N) r - 2)
    (hn1 : 1 ≤ n') (hn2 : n' ≤ genGridSize M (by omega : 2 ≤ M) r - 2) :
    (x, y) ∈ genVoronoiBin (by omega : 2 ≤ N) (by omega : 2 ≤ M) r P₁ P₂ m' n' ↔
      ∀ (k l : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ genGridSize N (by omega : 2 ≤ N) r - 2)
        (hl1 : 1 ≤ l) (hl2 : l ≤ genGridSize M (by omega : 2 ≤ M) r - 2),
        (x - P₁.pts (genGridEmb (by omega : 2 ≤ N) r ⟨m', by omega⟩)) ^ 2 +
            (y - P₂.pts (genGridEmb (by omega : 2 ≤ M) r ⟨n', by omega⟩)) ^ 2 ≤
          (x - P₁.pts (genGridEmb (by omega : 2 ≤ N) r ⟨k, by omega⟩)) ^ 2 +
            (y - P₂.pts (genGridEmb (by omega : 2 ≤ M) r ⟨l, by omega⟩)) ^ 2 := by
  have hx_iff := mem_genIntervalBin_iff_nearest hN hr P₁ hx hm1 hm2
  have hy_iff := mem_genIntervalBin_iff_nearest hM hr P₂ hy hn1 hn2
  simp only [genVoronoiBin, Set.mem_prod, hx_iff, hy_iff]
  constructor
  · intro ⟨hxm, hyn⟩ k l hk1 hk2 hl1 hl2
    have h1 : (x - P₁.pts (genGridEmb (by omega : 2 ≤ N) r ⟨m', by omega⟩)) ^ 2 ≤
        (x - P₁.pts (genGridEmb (by omega : 2 ≤ N) r ⟨k, by omega⟩)) ^ 2 :=
      sq_le_sq.mpr (hxm k hk1 hk2)
    have h2 : (y - P₂.pts (genGridEmb (by omega : 2 ≤ M) r ⟨n', by omega⟩)) ^ 2 ≤
        (y - P₂.pts (genGridEmb (by omega : 2 ≤ M) r ⟨l, by omega⟩)) ^ 2 :=
      sq_le_sq.mpr (hyn l hl1 hl2)
    linarith
  · intro hdist
    refine ⟨fun k hk1 hk2 ↦ sq_le_sq.mp ?_, fun l hl1 hl2 ↦ sq_le_sq.mp ?_⟩
    · have := hdist k n' hk1 hk2 hn1 hn2
      linarith
    · have := hdist m' l hm1 hm2 hl1 hl2
      linarith

/-- Union of all interior Voronoi cells `genVoronoiBin` covers `[0, 1] × [0, 1]`. -/
theorem iUnion_genVoronoiBin_eq_unitSquare {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    {r : ℕ} (hr : 1 ≤ r) (P₁ : UnitPartition N) (P₂ : UnitPartition M) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ m' n' : ℕ, 1 ≤ m' ∧ m' ≤ genGridSize N (by omega : 2 ≤ N) r - 2 ∧
      1 ≤ n' ∧ n' ≤ genGridSize M (by omega : 2 ≤ M) r - 2 ∧
      (x, y) ∈ genVoronoiBin (by omega : 2 ≤ N) (by omega : 2 ≤ M) r P₁ P₂ m' n' := by
  have h1d : ∀ {K : ℕ} (hK : 3 ≤ K) (P : UnitPartition K) {z : ℝ}, z ∈ Icc (0 : ℝ) 1 →
      ∃ m' : ℕ, 1 ≤ m' ∧ m' ≤ genGridSize K (by omega : 2 ≤ K) r - 2 ∧
        z ∈ genIntervalBin (by omega : 2 ≤ K) r P m' := by
    intro K hK P z hz
    have h3 := three_le_genGridSize hK hr
    let S : Finset ℕ := Finset.Icc 1 (genGridSize K (by omega) r - 2)
    have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨m', hm'_mem, hm'_min⟩ := Finset.exists_min_image S
      (fun k ↦ if hk : k < genGridSize K (by omega) r then
        |z - P.pts (genGridEmb (by omega) r ⟨k, hk⟩)| else 0) hS
    have hm'12 := Finset.mem_Icc.mp hm'_mem
    refine ⟨m', hm'12.1, hm'12.2, ?_⟩
    rw [mem_genIntervalBin_iff_nearest hK hr P hz hm'12.1 hm'12.2]
    intro k hk1 hk2
    have hmin := hm'_min k (Finset.mem_Icc.mpr ⟨hk1, hk2⟩)
    rw [dite_eq_left (by omega), dite_eq_left (by omega)] at hmin
    exact hmin
  obtain ⟨m', hm1, hm2, hxm⟩ := h1d hN P₁ hx
  obtain ⟨n', hn1, hn2, hyn⟩ := h1d hM P₂ hy
  exact ⟨m', n', hm1, hm2, hn1, hn2, ⟨hxm, hyn⟩⟩

/-- Interior Voronoi cell indices `(m', n')` intersected by the graph of `c : GridChain` at
resolution `r`. -/
noncomputable def genIntersectedBins {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (hN3 : 3 ≤ N) (hM3 : 3 ≤ M) {r : ℕ} (_hr : 1 ≤ r)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 (genGridSize N (by omega) r - 2) ×ˢ
    Finset.Icc 1 (genGridSize M (by omega) r - 2)).filter fun mn ↦
      ∃ t ∈ Icc (0 : ℝ) 1,
        (t, c.eval P₁ P₂ t) ∈ genVoronoiBin (by omega) (by omega) r P₁ P₂ mn.1 mn.2

/-- Membership characterization for `genIntersectedBins`. -/
@[grind =]
theorem mem_genIntersectedBins {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (hN3 : 3 ≤ N) (hM3 : 3 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (mn : ℕ × ℕ) :
    mn ∈ genIntersectedBins P₁ P₂ hN3 hM3 hr c ↔
      1 ≤ mn.1 ∧ mn.1 ≤ genGridSize N (by omega) r - 2 ∧
      1 ≤ mn.2 ∧ mn.2 ≤ genGridSize M (by omega) r - 2 ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        (t, c.eval P₁ P₂ t) ∈ genVoronoiBin (by omega) (by omega) r P₁ P₂ mn.1 mn.2 := by
  classical
  exact (by simp [genIntersectedBins, and_assoc] :
    mn ∈ genIntersectedBins P₁ P₂ hN3 hM3 hr c ↔
      1 ≤ mn.1 ∧ mn.1 ≤ genGridSize N (by omega) r - 2 ∧
      1 ≤ mn.2 ∧ mn.2 ≤ genGridSize M (by omega) r - 2 ∧
      ∃ t ∈ Icc (0 : ℝ) 1,
        (t, c.eval P₁ P₂ t) ∈ genVoronoiBin (by omega) (by omega) r P₁ P₂ mn.1 mn.2)

/-- Linear-time bin cardinality bound for arbitrary `N, M ≥ 3`: any strictly monotone graph
intersects at most `4 * 2 ^ r` Voronoi bins. -/
theorem card_genIntersectedBins_linear_le {N M : ℕ} (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (hN3 : 3 ≤ N) (hM3 : 3 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) :
    (genIntersectedBins P₁ P₂ hN3 hM3 hr c).card ≤ 4 * 2 ^ r := by
  let D := genIntersectedBins P₁ P₂ hN3 hM3 hr c
  have hD_diag : ∀ s : ℕ, (D.filter fun mn ↦ mn.1 + mn.2 = s).card ≤ 2 := by
    intro s
    by_contra hgt
    have h2lt : 2 < (D.filter fun mn ↦ mn.1 + mn.2 = s).card := by omega
    rw [Finset.two_lt_card_iff] at h2lt
    rcases h2lt with ⟨a, b, c₀, ha, hb, hc, hab, hac, hbc⟩
    have ha_sum : a.1 + a.2 = s := (Finset.mem_filter.mp ha).2
    have hb_sum : b.1 + b.2 = s := (Finset.mem_filter.mp hb).2
    have hc_sum : c₀.1 + c₀.2 = s := (Finset.mem_filter.mp hc).2
    have hno_jump : ∀ u v : ℕ × ℕ,
        u ∈ D → v ∈ D → u.1 + u.2 = s → v.1 + v.2 = s → u.1 + 1 < v.1 → False := by
      intro u v hu hv hus hvs hgap
      rcases (mem_genIntersectedBins P₁ P₂ hN3 hM3 hr c u).mp hu with
        ⟨hu1a, hu1b, hu2a, hu2b, t₁, _, hb1⟩
      rcases (mem_genIntersectedBins P₁ P₂ hN3 hM3 hr c v).mp hv with
        ⟨hv1a, hv1b, hv2a, hv2b, t₂, _, hb2⟩
      have hxt : genBoundary (by omega) r P₁ u.1 < genBoundary (by omega) r P₁ (v.1 - 1) :=
        genBoundary_strictMono hN3 hr P₁ (by omega) (by omega)
      have ht_lt : t₁ < t₂ := hb1.1.2.trans_lt (hxt.trans_le hb2.1.1)
      have hy_lt : c.eval P₁ P₂ t₁ < c.eval P₁ P₂ t₂ := c.strictMono_eval P₁ P₂ ht_lt
      have hyt : genBoundary (by omega) r P₂ v.2 ≤ genBoundary (by omega) r P₂ (u.2 - 1) := by
        by_cases heq : v.2 = u.2 - 1
        · rw [heq]
        · exact (genBoundary_strictMono hM3 hr P₂ (by omega) (by omega)).le
      have hy_le : c.eval P₁ P₂ t₂ ≤ c.eval P₁ P₂ t₁ :=
        hb2.2.2.trans (hyt.trans hb1.2.1)
      linarith
    have hne1 : a.1 ≠ b.1 := fun h ↦ hab (Prod.ext h (by omega))
    have hne2 : a.1 ≠ c₀.1 := fun h ↦ hac (Prod.ext h (by omega))
    have hne3 : b.1 ≠ c₀.1 := fun h ↦ hbc (Prod.ext h (by omega))
    rcases lt_or_gt_of_ne hne1 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hne2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hne3 with h3' | h3'
    · exact hno_jump a c₀ (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hc).1 ha_sum hc_sum
        (by omega)
    · exact hno_jump a b (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 ha_sum hb_sum
        (by omega)
    · omega
    · exact hno_jump c₀ b (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hb).1 hc_sum hb_sum
        (by omega)
    · exact hno_jump b c₀ (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1 hb_sum hc_sum
        (by omega)
    · omega
    · exact hno_jump b a (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).1 hb_sum ha_sum
        (by omega)
    · exact hno_jump c₀ a (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp ha).1 hc_sum ha_sum
        (by omega)
  let top := (genGridSize N (by omega) r - 2) + (genGridSize M (by omega) r - 2)
  have hmaps : ∀ mn ∈ D, mn.1 + mn.2 ∈ Finset.Icc 2 top := by
    intro mn hmn
    rcases (mem_genIntersectedBins P₁ P₂ hN3 hM3 hr c mn).mp hmn with ⟨h1, h2, h3, h4, _⟩
    exact Finset.mem_Icc.mpr ⟨by omega, by dsimp [top]; omega⟩
  have hleN := genGridSize_le (by omega : 2 ≤ N) r
  have hleM := genGridSize_le (by omega : 2 ≤ M) r
  have h3N := three_le_genGridSize hN3 hr
  have h3M := three_le_genGridSize hM3 hr
  calc
    D.card = ∑ s ∈ Finset.Icc 2 top, (D.filter fun mn ↦ mn.1 + mn.2 = s).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext mn; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨mn.1 + mn.2, hmaps mn h, h, rfl⟩, fun ⟨_, _, h, _⟩ ↦ h⟩
      · intro s₁ _ s₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro mn h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    _ ≤ ∑ _s ∈ Finset.Icc 2 top, 2 := Finset.sum_le_sum fun s _ ↦ hD_diag s
    _ = (Finset.Icc 2 top).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 * 2 ^ r := by
      rw [Nat.card_Icc]
      dsimp [top]
      omega

private noncomputable def genStripHoriz {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (r lstrp : ℕ)
    (mn : ℕ × ℕ) : Finset (Fin N × Fin M) :=
  if hn : mn.2 < genGridSize M hM r then
    let S : Finset ℕ :=
      (Finset.Icc (max 1 (mn.1 - lstrp)) mn.1).filter (fun x ↦ x < genGridSize N hN r)
    S.attach.image fun i' ↦
      (genGridEmb hN r ⟨i'.1, by exact (Finset.mem_filter.mp i'.2).2⟩,
       genGridEmb hM r ⟨mn.2, hn⟩)
  else ∅

private noncomputable def genStripVert {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) (r lstrp : ℕ)
    (mn : ℕ × ℕ) : Finset (Fin N × Fin M) :=
  if hm : mn.1 < genGridSize N hN r then
    let S : Finset ℕ :=
      (Finset.Icc (max 1 (mn.2 - lstrp)) mn.2).filter (fun y ↦ y < genGridSize M hM r)
    S.attach.image fun j' ↦
      (genGridEmb hN r ⟨mn.1, hm⟩,
       genGridEmb hM r ⟨j'.1, by exact (Finset.mem_filter.mp j'.2).2⟩)
  else ∅

/-- General-grid adapting strip vertex set `R(D, lstrp)` at resolution `r`. -/
noncomputable def genAdaptingStrip {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (_hN3 : 3 ≤ N) (_hM3 : 3 ≤ M) {r : ℕ} (_hr : 1 ≤ r)
    (D : Finset (ℕ × ℕ)) (lstrp : ℕ) : Finset (Fin N × Fin M) :=
  insert (gridOrigin hN hM)
    (insert (gridTerminal hN hM)
      (D.biUnion fun mn ↦ genStripHoriz hN hM r lstrp mn ∪ genStripVert hN hM r lstrp mn))

/-- Membership characterization for `genAdaptingStrip`. -/
theorem mem_genAdaptingStrip {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hN3 : 3 ≤ N) (hM3 : 3 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (ℕ × ℕ)) (lstrp : ℕ) (p : Fin N × Fin M) :
    p ∈ genAdaptingStrip hN hM hN3 hM3 hr D lstrp ↔
      p = gridOrigin hN hM ∨ p = gridTerminal hN hM ∨
        ∃ mn ∈ D,
          (∃ (i' : ℕ) (hi : i' < genGridSize N hN r) (hn : mn.2 < genGridSize M hM r),
            max 1 (mn.1 - lstrp) ≤ i' ∧ i' ≤ mn.1 ∧
            p = (genGridEmb hN r ⟨i', hi⟩, genGridEmb hM r ⟨mn.2, hn⟩)) ∨
          (∃ (j' : ℕ) (hj : j' < genGridSize M hM r) (hm : mn.1 < genGridSize N hN r),
            max 1 (mn.2 - lstrp) ≤ j' ∧ j' ≤ mn.2 ∧
            p = (genGridEmb hN r ⟨mn.1, hm⟩, genGridEmb hM r ⟨j', hj⟩)) := by
  simp only [genAdaptingStrip, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union]
  refine or_congr_right (or_congr_right (exists_congr fun mn ↦ and_congr_right fun _ ↦
    or_congr ?_ ?_))
  · constructor
    · intro hp
      dsimp [genStripHoriz] at hp
      split_ifs at hp with hn
      · rw [Finset.mem_image] at hp
        rcases hp with ⟨⟨i', hi'⟩, _, rfl⟩
        have hflt := Finset.mem_filter.mp hi'
        have hrng := Finset.mem_Icc.mp hflt.1
        exact ⟨i', hflt.2, hn, hrng.1, hrng.2, rfl⟩
      · cases hp
    · rintro ⟨i', hi, hn, h1, h2, rfl⟩
      dsimp [genStripHoriz]
      rw [dite_eq_left hn, Finset.mem_image]
      exact ⟨⟨i', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hi⟩⟩,
        Finset.mem_attach _ _, rfl⟩
  · constructor
    · intro hp
      dsimp [genStripVert] at hp
      split_ifs at hp with hm
      · rw [Finset.mem_image] at hp
        rcases hp with ⟨⟨j', hj'⟩, _, rfl⟩
        have hflt := Finset.mem_filter.mp hj'
        have hrng := Finset.mem_Icc.mp hflt.1
        exact ⟨j', hflt.2, hm, hrng.1, hrng.2, rfl⟩
      · cases hp
    · rintro ⟨j', hj, hm, h1, h2, rfl⟩
      dsimp [genStripVert]
      rw [dite_eq_left hm, Finset.mem_image]
      exact ⟨⟨j', Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, hj⟩⟩,
        Finset.mem_attach _ _, rfl⟩

/-- `genAdaptingStrip` satisfies `IsValidGridSet` whenever `D ⊆ [1, NI - 2] × [1, NJ - 2]`. -/
theorem isValidGridSet_genAdaptingStrip {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hN3 : 3 ≤ N) (hM3 : 3 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    {D : Finset (ℕ × ℕ)}
    (hD : ∀ mn ∈ D, 1 ≤ mn.1 ∧ mn.1 ≤ genGridSize N hN r - 2 ∧
      1 ≤ mn.2 ∧ mn.2 ≤ genGridSize M hM r - 2) (lstrp : ℕ) :
    IsValidGridSet hN hM (genAdaptingStrip hN hM hN3 hM3 hr D lstrp) := by
  have h3N := three_le_genGridSize hN3 hr
  have h3M := three_le_genGridSize hM3 hr
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · change gridOrigin hN hM ∈ genAdaptingStrip hN hM hN3 hM3 hr D lstrp
    rw [genAdaptingStrip, Finset.mem_insert]; left; rfl
  · change gridTerminal hN hM ∈ genAdaptingStrip hN hM hN3 hM3 hr D lstrp
    rw [genAdaptingStrip, Finset.mem_insert, Finset.mem_insert]; right; left; rfl
  simp only [genAdaptingStrip, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union] at hp
  rcases hp with rfl | rfl | ⟨mn, hmnD, hp1 | hp2⟩
  · left; rfl
  · right; left; rfl
  · right; right
    dsimp [genStripHoriz] at hp1
    rcases hD mn hmnD with ⟨_, hm2, hn1, hn2⟩
    have hn : mn.2 < genGridSize M hM r := by omega
    rw [dite_eq_left hn, Finset.mem_image] at hp1
    rcases hp1 with ⟨⟨i', hi'_mem⟩, _, rfl⟩
    have hi'_flt := Finset.mem_filter.mp hi'_mem
    have hi'_rng := Finset.mem_Icc.mp hi'_flt.1
    have hi : i' < genGridSize N hN r := hi'_flt.2
    have hi1 : 1 ≤ i' := le_trans (le_max_left _ _) hi'_rng.1
    have hlt1 : 0 < (genGridEmb hN r ⟨i', hi⟩).1 := by
      have h := genGridEmb_strictMono hN r (Fin.lt_def.mpr (by dsimp; omega) :
        (⟨0, by omega⟩ : Fin _) < ⟨i', hi⟩)
      rwa [genGridEmb_zero] at h
    have hlt2 : (genGridEmb hN r ⟨i', hi⟩).1 < N - 1 := by
      have h := genGridEmb_strictMono hN r (Fin.lt_def.mpr (by dsimp; omega) :
        ⟨i', hi⟩ < (⟨genGridSize N hN r - 1, by omega⟩ : Fin _))
      rwa [genGridEmb_last] at h
    have hlt3 : 0 < (genGridEmb hM r ⟨mn.2, hn⟩).1 := by
      have h := genGridEmb_strictMono hM r (Fin.lt_def.mpr (by dsimp; omega) :
        (⟨0, by omega⟩ : Fin _) < ⟨mn.2, hn⟩)
      rwa [genGridEmb_zero] at h
    have hlt4 : (genGridEmb hM r ⟨mn.2, hn⟩).1 < M - 1 := by
      have h := genGridEmb_strictMono hM r (Fin.lt_def.mpr (by dsimp; omega) :
        ⟨mn.2, hn⟩ < (⟨genGridSize M hM r - 1, by omega⟩ : Fin _))
      rwa [genGridEmb_last] at h
    exact ⟨hlt1, hlt2, hlt3, hlt4⟩
  · right; right
    dsimp [genStripVert] at hp2
    rcases hD mn hmnD with ⟨hm1, hm2, _, hn2⟩
    have hm : mn.1 < genGridSize N hN r := by omega
    rw [dite_eq_left hm, Finset.mem_image] at hp2
    rcases hp2 with ⟨⟨j', hj'_mem⟩, _, rfl⟩
    have hj'_flt := Finset.mem_filter.mp hj'_mem
    have hj'_rng := Finset.mem_Icc.mp hj'_flt.1
    have hj : j' < genGridSize M hM r := hj'_flt.2
    have hj1 : 1 ≤ j' := le_trans (le_max_left _ _) hj'_rng.1
    have hlt1 : 0 < (genGridEmb hN r ⟨mn.1, hm⟩).1 := by
      have h := genGridEmb_strictMono hN r (Fin.lt_def.mpr (by dsimp; omega) :
        (⟨0, by omega⟩ : Fin _) < ⟨mn.1, hm⟩)
      rwa [genGridEmb_zero] at h
    have hlt2 : (genGridEmb hN r ⟨mn.1, hm⟩).1 < N - 1 := by
      have h := genGridEmb_strictMono hN r (Fin.lt_def.mpr (by dsimp; omega) :
        ⟨mn.1, hm⟩ < (⟨genGridSize N hN r - 1, by omega⟩ : Fin _))
      rwa [genGridEmb_last] at h
    have hlt3 : 0 < (genGridEmb hM r ⟨j', hj⟩).1 := by
      have h := genGridEmb_strictMono hM r (Fin.lt_def.mpr (by dsimp; omega) :
        (⟨0, by omega⟩ : Fin _) < ⟨j', hj⟩)
      rwa [genGridEmb_zero] at h
    have hlt4 : (genGridEmb hM r ⟨j', hj⟩).1 < M - 1 := by
      have h := genGridEmb_strictMono hM r (Fin.lt_def.mpr (by dsimp; omega) :
        ⟨j', hj⟩ < (⟨genGridSize M hM r - 1, by omega⟩ : Fin _))
      rwa [genGridEmb_last] at h
    exact ⟨hlt1, hlt2, hlt3, hlt4⟩

/-- Cardinality bound for `genAdaptingStrip`. -/
theorem card_genAdaptingStrip_le {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hN3 : 3 ≤ N) (hM3 : 3 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    (D : Finset (ℕ × ℕ)) (lstrp : ℕ) :
    (genAdaptingStrip hN hM hN3 hM3 hr D lstrp).card ≤ 2 + 2 * (lstrp + 1) * D.card := by
  let U : Finset (Fin N × Fin M) :=
    D.biUnion fun mn ↦ genStripHoriz hN hM r lstrp mn ∪ genStripVert hN hM r lstrp mn
  change (insert (gridOrigin hN hM) (insert (gridTerminal hN hM) U)).card ≤ _
  have h1 := Finset.card_insert_le (gridOrigin hN hM) (insert (gridTerminal hN hM) U)
  have h2 := Finset.card_insert_le (gridTerminal hN hM) U
  have hbi : U.card ≤ ∑ mn ∈ D,
      (genStripHoriz hN hM r lstrp mn ∪ genStripVert hN hM r lstrp mn).card :=
    Finset.card_biUnion_le
  have hsum : (∑ mn ∈ D,
      (genStripHoriz hN hM r lstrp mn ∪ genStripVert hN hM r lstrp mn).card) ≤
      ∑ _mn ∈ D, (2 * (lstrp + 1)) := by
    refine Finset.sum_le_sum fun mn _ ↦ (Finset.card_union_le _ _).trans ?_
    have hc1 : (genStripHoriz hN hM r lstrp mn).card ≤ lstrp + 1 := by
      dsimp [genStripHoriz]
      split_ifs with hn
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_attach]
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        omega
      · simp
    have hc2 : (genStripVert hN hM r lstrp mn).card ≤ lstrp + 1 := by
      dsimp [genStripVert]
      split_ifs with hm
      · refine Finset.card_image_le.trans ?_
        rw [Finset.card_attach]
        refine (Finset.card_filter_le _ _).trans ?_
        rw [Nat.card_Icc]
        omega
      · simp
    omega
  rw [Finset.sum_const, smul_eq_mul, mul_comm D.card _] at hsum
  omega

/-- Combined linear-size bound on the general-grid adapting strip at resolution `r`:
`#(genAdaptingStrip ... (genIntersectedBins P₁ P₂ c) lstrp) ≤ 2 + 8 * (lstrp + 1) * 2^r`. -/
theorem card_genAdaptingStrip_intersectedBins_le {N M : ℕ} (P₁ : UnitPartition N)
    (P₂ : UnitPartition M) (hN3 : 3 ≤ N) (hM3 : 3 ≤ M) {r : ℕ} (hr : 1 ≤ r)
    {R : Finset (Fin N × Fin M)} (c : GridChain P₁.hN P₂.hN R) (lstrp : ℕ) :
    (genAdaptingStrip P₁.hN P₂.hN hN3 hM3 hr
      (genIntersectedBins P₁ P₂ hN3 hM3 hr c) lstrp).card ≤ 2 + 8 * (lstrp + 1) * 2 ^ r := by
  refine (card_genAdaptingStrip_le P₁.hN P₂.hN hN3 hM3 hr _ lstrp).trans ?_
  have hD := card_genIntersectedBins_linear_le P₁ P₂ hN3 hM3 hr c
  have hmul : 2 * (lstrp + 1) * (genIntersectedBins P₁ P₂ hN3 hM3 hr c).card ≤
      2 * (lstrp + 1) * (4 * 2 ^ r) :=
    Nat.mul_le_mul_left _ hD
  linarith

/-! ### 3. General-Grid Algorithm `adapt-DP` and Diagonal Self-Alignment -/

/-- Iterative state of general-grid Algorithm `adapt-DP` on `Fin N × Fin M` (`2 ≤ N`, `2 ≤ M`). -/
structure AdaptDPGenState (N M : ℕ) (hN : 2 ≤ N) (hM : 2 ≤ M) where
  /-- Current valid vertex set `R ⊆ Fin N × Fin M`. -/
  gridSet : Finset (Fin N × Fin M)
  /-- Validity proof for `gridSet`. -/
  valid : IsValidGridSet hN hM gridSet
  /-- Current optimal chain in `GridChain hN hM gridSet`. -/
  chain : GridChain hN hM gridSet

private noncomputable def adaptDPStepGenGrid {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (lstrp r : ℕ) (hr : 1 ≤ r)
    (st : AdaptDPGenState N M P₁.hN P₂.hN) : Finset (Fin N × Fin M) :=
  if h3 : 3 ≤ N ∧ 3 ≤ M then
    genAdaptingStrip P₁.hN P₂.hN h3.1 h3.2 hr
      (genIntersectedBins P₁ P₂ h3.1 h3.2 hr st.chain) lstrp
  else
    {gridOrigin P₁.hN P₂.hN, gridTerminal P₁.hN P₂.hN}

private lemma isValidGridSet_adaptDPStepGenGrid {N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (lstrp r : ℕ) (hr : 1 ≤ r)
    (st : AdaptDPGenState N M P₁.hN P₂.hN) :
    IsValidGridSet P₁.hN P₂.hN (adaptDPStepGenGrid P₁ P₂ lstrp r hr st) := by
  dsimp only [adaptDPStepGenGrid]
  split_ifs with h3
  · exact isValidGridSet_genAdaptingStrip P₁.hN P₂.hN h3.1 h3.2 hr (fun mn hmn ↦ by
      have h := (mem_genIntersectedBins P₁ P₂ h3.1 h3.2 hr st.chain mn).mp hmn
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) lstrp
  · exact ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
      fun p hp ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · left; rfl
        · right; left; rfl⟩

/-- Single resolution step `r` (`1 ≤ r`) of general-grid Algorithm `adapt-DP`: when `3 ≤ N` and
`3 ≤ M`, extracts `D = genIntersectedBins`, builds `R' = genAdaptingStrip`, and computes
`dpBacktrackChain` on `(R', ω)`; when `N = 2` or `M = 2`, no strict interior vertices exist so DP
runs on `{gridOrigin, gridTerminal}`. -/
noncomputable def adaptDPStepGen {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp r : ℕ) (hr : 1 ≤ r)
    (st : AdaptDPGenState N M P₁.hN P₂.hN) : AdaptDPGenState N M P₁.hN P₂.hN :=
  let R' := adaptDPStepGenGrid P₁ P₂ lstrp r hr st
  let hvalid := isValidGridSet_adaptDPStepGenGrid P₁ P₂ lstrp r hr st
  { gridSet := R'
    valid := hvalid
    chain := dpBacktrackChain P₁ P₂ R' ω q₁ q₂Interp hvalid }

/-- Recursive loop for general-grid Algorithm `adapt-DP` from `r = 1` up to `r`, starting from the
initial diagonal chain on `{(0, 0), (N - 1, M - 1)}`. -/
noncomputable def adaptDPLoopGen {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) : ℕ → AdaptDPGenState N M P₁.hN P₂.hN
  | 0 =>
    let R0 : Finset (Fin N × Fin M) :=
      {gridOrigin P₁.hN P₂.hN, gridTerminal P₁.hN P₂.hN}
    have hvalid0 : IsValidGridSet P₁.hN P₂.hN R0 :=
      ⟨Finset.mem_insert_self _ _,
       Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
       fun p hp ↦ by
         simp only [R0, Finset.mem_insert, Finset.mem_singleton] at hp
         rcases hp with rfl | rfl
         · left; rfl
         · right; left; rfl⟩
    { gridSet := R0
      valid := hvalid0
      chain := diagonalGridChain P₁.hN P₂.hN hvalid0.isEndpointGridSet }
  | r + 1 =>
    adaptDPStepGen P₁ P₂ q₁ q₂Interp ω lstrp (r + 1) (Nat.succ_pos r)
      (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp r)

/-- Chain and grid-set specification for a single step `adaptDPStepGen`. -/
theorem adaptDPStepGen_eq {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp r : ℕ) (hr : 1 ≤ r)
    (st : AdaptDPGenState N M P₁.hN P₂.hN) :
    (adaptDPStepGen P₁ P₂ q₁ q₂Interp ω lstrp r hr st).gridSet =
      (if h3 : 3 ≤ N ∧ 3 ≤ M then
        genAdaptingStrip P₁.hN P₂.hN h3.1 h3.2 hr
          (genIntersectedBins P₁ P₂ h3.1 h3.2 hr st.chain) lstrp
      else {gridOrigin P₁.hN P₂.hN, gridTerminal P₁.hN P₂.hN}) ∧
    (adaptDPStepGen P₁ P₂ q₁ q₂Interp ω lstrp r hr st).chain =
      dpBacktrackChain P₁ P₂ (adaptDPStepGen P₁ P₂ q₁ q₂Interp ω lstrp r hr st).gridSet
        ω q₁ q₂Interp (adaptDPStepGen P₁ P₂ q₁ q₂Interp ω lstrp r hr st).valid :=
  ⟨rfl, rfl⟩

/-- Base grid set of `adaptDPLoopGen` at level `0`. -/
theorem adaptDPLoopGen_eq_zero {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp 0).gridSet =
      {gridOrigin P₁.hN P₂.hN, gridTerminal P₁.hN P₂.hN} := by
  simp [adaptDPLoopGen]

/-- Inductive step of `adaptDPLoopGen` at level `r + 1`. -/
theorem adaptDPLoopGen_eq_succ {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp r : ℕ) :
    adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (r + 1) =
      adaptDPStepGen P₁ P₂ q₁ q₂Interp ω lstrp (r + 1) (Nat.succ_pos r)
        (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp r) := by
  simp only [adaptDPLoopGen]

/-- Full general-grid Algorithm `adapt-DP`: runs `adaptDPLoopGen` for `genNumLevels N M` levels
and evaluates Procedure `opt-diffeom` on the final adapting strip. -/
@[expose] noncomputable def adaptDPGen {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) (m : Fin N) : ℝ :=
  let st := adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (genNumLevels N M)
  optDiffeom P₁ P₂ st.gridSet ω q₁ q₂Interp m

/-- Definitional unfolding of `adaptDPGen`. -/
theorem adaptDPGen_def {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) (m : Fin N) :
    adaptDPGen P₁ P₂ q₁ q₂Interp ω lstrp m =
      optDiffeom P₁ P₂
        (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (genNumLevels N M)).gridSet
        ω q₁ q₂Interp m := rfl

private lemma adaptDPLoopGen_succ_optimal {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp k : ℕ) :
    let st := adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (k + 1)
    ∀ {c : GridChain P₁.hN P₂.hN st.gridSet},
      IsOmegaAdmissibleChain ω c →
      adjPathEnergy P₁ P₂ q₁ q₂Interp st.chain ≤ adjPathEnergy P₁ P₂ q₁ q₂Interp c := by
  intro st c hc
  exact adjPathEnergy_dpBacktrackChain_le P₁ P₂ _ ω q₁ q₂Interp st.valid hc

/-- Energy optimality on the final adapting strip: the chain produced by
`adaptDPLoopGen ... (genNumLevels N M)` minimizes `adjPathEnergy` over all `ω`-admissible chains
supported in the final strip `(adaptDPLoopGen ...).gridSet`. -/
theorem adaptDPLoopGen_optimal_on_finalStrip {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    let st := adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (genNumLevels N M)
    ∀ {c : GridChain P₁.hN P₂.hN st.gridSet},
      IsOmegaAdmissibleChain ω c →
      adjPathEnergy P₁ P₂ q₁ q₂Interp st.chain ≤ adjPathEnergy P₁ P₂ q₁ q₂Interp c := by
  suffices h : ∀ L : ℕ, 1 ≤ L →
      let st := adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp L
      ∀ {c : GridChain P₁.hN P₂.hN st.gridSet},
        IsOmegaAdmissibleChain ω c →
        adjPathEnergy P₁ P₂ q₁ q₂Interp st.chain ≤ adjPathEnergy P₁ P₂ q₁ q₂Interp c by
    intro st c hc
    exact h (genNumLevels N M) (one_le_genNumLevels N M) hc
  intro L hL
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
  exact adaptDPLoopGen_succ_optimal P₁ P₂ q₁ q₂Interp ω lstrp k

/-- Initial boundary value `adaptDPGen ... ⟨0, _⟩ = 0`. -/
@[simp, grind =]
theorem adaptDPGen_zero {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    adaptDPGen P₁ P₂ q₁ q₂Interp ω lstrp ⟨0, by have := P₁.hN; omega⟩ = 0 := by
  rw [adaptDPGen_def]
  exact optDiffeom_zero P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (genNumLevels N M)).valid

/-- Terminal boundary value `adaptDPGen ... ⟨N - 1, _⟩ = 1`. -/
@[simp, grind =]
theorem adaptDPGen_last {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    adaptDPGen P₁ P₂ q₁ q₂Interp ω lstrp ⟨N - 1, by have := P₁.hN; omega⟩ = 1 := by
  rw [adaptDPGen_def]
  exact optDiffeom_last P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (genNumLevels N M)).valid

/-- Strict monotonicity of the discretized diffeomorphism produced by general-grid `adapt-DP`. -/
theorem adaptDPGen_strictMono {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) :
    StrictMono (adaptDPGen P₁ P₂ q₁ q₂Interp ω lstrp) :=
  optDiffeom_strictMono P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (genNumLevels N M)).valid

/-- Range containment `adaptDPGen ... m ∈ [0, 1]`. -/
theorem adaptDPGen_mem_Icc {d N M : ℕ}
    (P₁ : UnitPartition N) (P₂ : UnitPartition M)
    (q₁ : Fin N → EuclideanSpace ℝ (Fin d))
    (q₂Interp : ℝ → EuclideanSpace ℝ (Fin d))
    (ω lstrp : ℕ) (m : Fin N) :
    adaptDPGen P₁ P₂ q₁ q₂Interp ω lstrp m ∈ Icc (0 : ℝ) 1 :=
  optDiffeom_mem_Icc P₁ P₂ _ ω q₁ q₂Interp
    (adaptDPLoopGen P₁ P₂ q₁ q₂Interp ω lstrp (genNumLevels N M)).valid m

private lemma genAdaptingStrip_diag_of_chain_diag {N : ℕ} (P : UnitPartition N)
    (hN3 : 3 ≤ N) {r : ℕ} (hr : 1 ≤ r)
    {R : Finset (Fin N × Fin N)} (c : GridChain P.hN P.hN R)
    (hdiag : ∀ s : Fin (c.numInterior + 2), (c.verts s).1 = (c.verts s).2)
    (lstrp : ℕ) :
    ∀ k : Fin (genGridSize N P.hN r),
      (genGridEmb P.hN r k, genGridEmb P.hN r k) ∈
        genAdaptingStrip P.hN P.hN hN3 hN3 hr (genIntersectedBins P P hN3 hN3 hr c) lstrp := by
  have h3 := three_le_genGridSize hN3 hr
  intro k
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hk_eq, genGridEmb_zero]
    exact Finset.mem_insert_self _ _
  · by_cases hkL : k.1 = genGridSize N P.hN r - 1
    · have hk_eq : k = ⟨genGridSize N P.hN r - 1, by omega⟩ := Fin.ext hkL
      rw [hk_eq, genGridEmb_last]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · have hk1 : 1 ≤ k.1 := by omega
      have hk2 : k.1 ≤ genGridSize N P.hN r - 2 := by omega
      let t : ℝ := P.pts (genGridEmb P.hN r k)
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := P.pts_mem_Icc _
      have hnd := genBoundary_lt_node_lt hN3 hr P k (by omega) (by omega)
      have ht_bin : t ∈ genIntervalBin P.hN r P k.1 := ⟨hnd.1.le, hnd.2.le⟩
      have heval : c.eval P P t = t := GridChain.eval_eq_id_of_diag P c hdiag t
      have hmn_mem : (k.1, k.1) ∈ genIntersectedBins P P hN3 hN3 hr c := by
        rw [mem_genIntersectedBins]
        refine ⟨hk1, hk2, hk1, hk2, t, ht_Icc, ?_⟩
        rw [heval]
        exact ⟨ht_bin, ht_bin⟩
      have hmem_horiz :
          (genGridEmb P.hN r k, genGridEmb P.hN r k) ∈
            genStripHoriz P.hN P.hN r lstrp (k.1, k.1) := by
        dsimp [genStripHoriz]
        split_ifs with hlt
        · rw [Finset.mem_image]
          refine ⟨⟨k.1, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨max_le hk1 (Nat.sub_le _ _), le_rfl⟩, k.2⟩⟩,
            Finset.mem_attach _ _, rfl⟩
        · exact absurd k.2 hlt
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      exact Finset.mem_biUnion.mpr ⟨(k.1, k.1), hmn_mem, Finset.mem_union_left _ hmem_horiz⟩

private lemma genAdaptingStrip_coords_mem_genGridFinset {N : ℕ} (P : UnitPartition N)
    (hN3 : 3 ≤ N) {r : ℕ} (hr : 1 ≤ r) (D : Finset (ℕ × ℕ)) (lstrp : ℕ) :
    ∀ p ∈ genAdaptingStrip P.hN P.hN hN3 hN3 hr D lstrp,
      p.1 ∈ genGridFinset N P.hN r ∧ p.2 ∈ genGridFinset N P.hN r := by
  intro p hp
  simp only [genAdaptingStrip, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_union] at hp
  rcases hp with rfl | rfl | ⟨mn, _, hp1 | hp2⟩
  · exact ⟨zero_mem_genGridFinset P.hN r, zero_mem_genGridFinset P.hN r⟩
  · exact ⟨last_mem_genGridFinset P.hN r, last_mem_genGridFinset P.hN r⟩
  · dsimp [genStripHoriz] at hp1
    split_ifs at hp1 with hn
    · rw [Finset.mem_image] at hp1
      rcases hp1 with ⟨⟨i', hi'_mem⟩, _, rfl⟩
      exact ⟨genGridEmb_mem P.hN r _, genGridEmb_mem P.hN r _⟩
    · cases hp1
  · dsimp [genStripVert] at hp2
    split_ifs at hp2 with hm
    · rw [Finset.mem_image] at hp2
      rcases hp2 with ⟨⟨j', hj'_mem⟩, _, rfl⟩
      exact ⟨genGridEmb_mem P.hN r _, genGridEmb_mem P.hN r _⟩
    · cases hp2

private lemma adaptDPLoopGen_diag_verts {d N : ℕ} (P : UnitPartition N) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) (lstrp : ℕ) :
    ∀ (r : ℕ) (s : Fin ((adaptDPLoopGen P P q₁ q₂Interp ω lstrp r).chain.numInterior + 2)),
      ((adaptDPLoopGen P P q₁ q₂Interp ω lstrp r).chain.verts s).1 =
        ((adaptDPLoopGen P P q₁ q₂Interp ω lstrp r).chain.verts s).2 := by
  intro r
  induction r with
  | zero =>
    intro s
    fin_cases s <;> rfl
  | succ r ih =>
    intro s
    let prev := adaptDPLoopGen P P q₁ q₂Interp ω lstrp r
    by_cases h3 : 3 ≤ N ∧ 3 ≤ N
    · have hS0 : (⟨0, by have := P.hN; omega⟩ : Fin N) ∈ genGridFinset N P.hN (r + 1) :=
        zero_mem_genGridFinset P.hN (r + 1)
      have hSdiag : ∀ m ∈ genGridFinset N P.hN (r + 1),
          (m, m) ∈ adaptDPStepGenGrid P P lstrp (r + 1) (Nat.succ_pos r) prev := by
        intro m hm
        dsimp only [adaptDPStepGenGrid]
        rw [dite_eq_left h3]
        obtain ⟨k, rfl⟩ := mem_range_genGridEmb P.hN (r + 1) hm
        exact genAdaptingStrip_diag_of_chain_diag P h3.1 (Nat.succ_pos r) _ ih lstrp k
      have hcoords : ∀ p ∈ adaptDPStepGenGrid P P lstrp (r + 1) (Nat.succ_pos r) prev,
          p.1 ∈ genGridFinset N P.hN (r + 1) ∧ p.2 ∈ genGridFinset N P.hN (r + 1) := by
        intro p hp
        dsimp only [adaptDPStepGenGrid] at hp
        rw [dite_eq_left h3] at hp
        exact genAdaptingStrip_coords_mem_genGridFinset P h3.1 (Nat.succ_pos r) _ lstrp p hp
      exact dpBacktrackChain_diag_of_subgrid P _ (genGridFinset N P.hN (r + 1)) hω _ hS0 hSdiag
        (fun p hp ↦ (hcoords p hp).1) (fun p hp ↦ (hcoords p hp).2) hself s
    · let S0 : Finset (Fin N) := {⟨0, by have := P.hN; omega⟩, ⟨N - 1, by have := P.hN; omega⟩}
      have hS0 : (⟨0, by have := P.hN; omega⟩ : Fin N) ∈ S0 := Finset.mem_insert_self _ _
      have hSdiag : ∀ m ∈ S0,
          (m, m) ∈ adaptDPStepGenGrid P P lstrp (r + 1) (Nat.succ_pos r) prev := by
        intro m hm
        dsimp only [adaptDPStepGenGrid]
        rw [dite_eq_right h3]
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hcoords : ∀ p ∈ adaptDPStepGenGrid P P lstrp (r + 1) (Nat.succ_pos r) prev,
          p.1 ∈ S0 ∧ p.2 ∈ S0 := by
        intro p hp
        dsimp only [adaptDPStepGenGrid] at hp
        rw [dite_eq_right h3] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      exact dpBacktrackChain_diag_of_subgrid P _ S0 hω _ hS0 hSdiag
        (fun p hp ↦ (hcoords p hp).1) (fun p hp ↦ (hcoords p hp).2) hself s

/-- Exact self-alignment identity for general-grid `adapt-DP`: whenever `1 ≤ ω` and
`q₁ m = q₂Interp (P.pts m)` at every partition node `m`, `adaptDPGen P P q₁ q₂Interp ω lstrp`
recovers the identity partition `P.pts` for arbitrary `N ≥ 2` and `lstrp : ℕ`. -/
theorem adaptDPGen_self {d N : ℕ} (P : UnitPartition N) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) (lstrp : ℕ) :
    adaptDPGen P P q₁ q₂Interp ω lstrp = P.pts := by
  have hN := P.hN
  let L := genNumLevels N N
  have hL : 1 ≤ L := one_le_genNumLevels N N
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hL)
  let st := adaptDPLoopGen P P q₁ q₂Interp ω lstrp L
  have hdiag : ∀ m : Fin N, (m, m) ∈ st.gridSet := by
    intro m
    change (m, m) ∈ (adaptDPLoopGen P P q₁ q₂Interp ω lstrp L).gridSet
    rw [hk]
    change (m, m) ∈ adaptDPStepGenGrid P P lstrp (k + 1) (Nat.succ_pos k)
      (adaptDPLoopGen P P q₁ q₂Interp ω lstrp k)
    dsimp only [adaptDPStepGenGrid]
    split_ifs with h3
    · have hih := adaptDPLoopGen_diag_verts P hω hself lstrp k
      have hpow : N - 1 ≤ 2 ^ L := sub_one_le_two_pow_genNumLevels_left N N
      rw [hk] at hpow
      have huniv : genGridFinset N P.hN (k + 1) = Finset.univ :=
        genGridFinset_eq_univ_of_le_pow P.hN hpow
      have hm : m ∈ genGridFinset N P.hN (k + 1) := by rw [huniv]; exact Finset.mem_univ m
      obtain ⟨idx, rfl⟩ := mem_range_genGridEmb P.hN (k + 1) hm
      exact genAdaptingStrip_diag_of_chain_diag P h3.1 (Nat.succ_pos k) _ hih lstrp idx
    · have hN2 : N = 2 := by omega
      have hm_lt : m.1 < N := m.2
      by_cases hm0 : m.1 = 0
      · have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
        rw [hm_eq]
        exact Finset.mem_insert_self _ _
      · have hm1 : m.1 = N - 1 := by omega
        have hm_eq : m = ⟨N - 1, by omega⟩ := Fin.ext hm1
        rw [hm_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  exact funext fun m ↦ optDiffeom_diag_self P st.gridSet hω st.valid hdiag hself m

/-- Zero diffeomorphism registration energy under exact nodal agreement for `adaptDPGen` when
`1 ≤ ω`. -/
theorem discrDiffeoEnergy_adaptDPGen_self {d N : ℕ} (P : UnitPartition N) {ω : ℕ} (hω : 1 ≤ ω)
    {q₁ : Fin N → EuclideanSpace ℝ (Fin d)} {q₂Interp : ℝ → EuclideanSpace ℝ (Fin d)}
    (hself : ∀ m : Fin N, q₁ m = q₂Interp (P.pts m)) (lstrp : ℕ) :
    discrDiffeoEnergy P q₁ q₂Interp (adaptDPGen P P q₁ q₂Interp ω lstrp) = 0 := by
  rw [adaptDPGen_self P hω hself lstrp, discrDiffeoEnergy_def]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [P.discreteDeriv_pts, Real.sqrt_one, one_smul, hself l, sub_self, norm_zero, sq, mul_zero,
    mul_zero]

end Papers.arxiv_2409_19380
