module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Bovier, Lisa Hartung, Frank den
   Hollander, "Self-repellent branching random walk", arXiv:2407.15533,
   https://arxiv.org/abs/2407.15533. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2407_15533.Defs
import Mathlib.Algebra.Order.Chebyshev

/-!
# Lattice Snapping, Repulsion Lower Bounds, and Bucket Decomposition

Formalization of Section 3.1 (`\label{ss.opint}`, lines 1001–1046 of `explosion-arxiv.tex`,
`arXiv:2407.15533`) on minimizing the single-generation collision count $I_{n,\varepsilon}(h)$
by lattice snapping and bounding collisions under spatial confinement.

## Main declarations

* `Papers.arxiv_2407_15533.snapToGrid`,
  `Papers.arxiv_2407_15533.gridIndex`,
  `Papers.arxiv_2407_15533.gridCount`: snapping each particle to the midpoint
  $\varepsilon(\ell + \tfrac12)$ of its $\varepsilon$-cell $[\varepsilon\ell, \varepsilon(\ell+1))$,
  cell index $\lfloor h(z)/\varepsilon\rfloor$, and cell occupation numbers $n_\ell$.
* `Papers.arxiv_2407_15533.collisionCountAt_snapToGrid`,
  `Papers.arxiv_2407_15533.collisionCountAt_snapToGrid_le`,
  `Papers.arxiv_2407_15533.collisionCountAt_snapToGrid_lt`: exact formula
  $\sum_{\ell} n_\ell(n_\ell - 1)$ for the snapped collision count, the lattice-snapping
  inequality $I_{n,\varepsilon}(h^*) \le I_{n,\varepsilon}(h)$, strictness when two particles in
  distinct cells lie at distance `< ε`, and the open-interval count identity
  `gridCount_eq_card_filter_Ioo` away from lattice points $\varepsilon \mathbb{Z}$.
* `Papers.arxiv_2407_15533.card_sq_le_card_mul_sum_sq_filter`,
  `Papers.arxiv_2407_15533.collisionCountAt_ge_of_spreadLength_lt`,
  `Papers.arxiv_2407_15533.collisionCountAt_ge_flat`,
  `Papers.arxiv_2407_15533.repulsionCost_ge_flat`: general Cauchy–Schwarz bucket lower bound and
  repaired confinement lower bound for intervals of length $\varepsilon \cdot 2^K$.
* `Papers.arxiv_2407_15533.flatLatticeConfig`,
  `Papers.arxiv_2407_15533.collisionCountAt_flatLatticeConfig`: explicit witness placing
  $2^{n-K}$ particles on each of $2^K$ equally spaced lattice sites in $[a, a + \varepsilon 2^K)$,
  achieving equality $2^K 2^{n-K}(2^{n-K} - 1)$.
* `Papers.arxiv_2407_15533.centeredBucketCount`: shifted bucket counts around an arbitrary
  reference point $m \in \mathbb{R}$ together with partition and collision lower-bound APIs.

## Source correspondence

* `\label{grid.1}` (`\label{grid.2}`–`\label{grid.5}`): `snapToGrid`,
  `collisionCountAt_snapToGrid`, `collisionCountAt_snapToGrid_le`,
  `collisionCountAt_snapToGrid_lt`, `gridCount_eq_card_filter_Ioo`.
* `\label{flat.1}`: `collisionCountAt_ge_flat`, `collisionCountAt_ge_flat_real`,
  `repulsionCost_ge_flat`, `flatLatticeConfig`, `collisionCountAt_flatLatticeConfig`.

## Formalization Notes

In `\label{flat.1}`, the source omits the scale factor $\varepsilon$ in the interval length
"$2^K$", states the confinement hypothesis without excluding closed endpoints (where two particles
at distance $\varepsilon$ in $[0, \varepsilon]$ have $0$ collisions), mixes $n$ and $N$, refers to
$I_{n,\varepsilon}$ as "repulsion cost", and lists $2^K + 2$ lattice sites instead of $2^K$. We
repair these by confining particles to a half-open interval $[a, a + \varepsilon 2^K)$ or assuming
strict spread $L_n < \varepsilon 2^K$, indexing consistently by $n$, separating $I_{n,\varepsilon}$
and $S_{\mathrm{rep}}$, and constructing the equality witness on $2^K$ sites via `binVal z % 2^K`.
-/

public section

namespace Papers.arxiv_2407_15533

/-! ### Lattice snapping and cell occupation counts -/

/-- Lattice-snapped configuration sending each particle `z` to the midpoint
$\varepsilon (\lfloor h(z) / \varepsilon \rfloor + \frac{1}{2})$ of its $\varepsilon$-cell. -/
noncomputable def snapToGrid (h : List Bool → ℝ) (ε : ℝ) : List Bool → ℝ :=
  fun z ↦ ε * (((⌊h z / ε⌋ : ℤ) : ℝ) + 1 / 2)

/-- Unfolding identity for `snapToGrid`. -/
theorem snapToGrid_def (h : List Bool → ℝ) (ε : ℝ) :
    snapToGrid h ε = fun z ↦ ε * (((⌊h z / ε⌋ : ℤ) : ℝ) + 1 / 2) := by rfl

/-- Pointwise evaluation of `snapToGrid`. -/
@[simp, grind =]
theorem snapToGrid_apply (h : List Bool → ℝ) (ε : ℝ) (z : List Bool) :
    snapToGrid h ε z = ε * (((⌊h z / ε⌋ : ℤ) : ℝ) + 1 / 2) := by rfl

/-- Integer cell index $\lfloor h(z) / \varepsilon \rfloor$ of particle `z` at scale `ε`. -/
noncomputable def gridIndex (h : List Bool → ℝ) (ε : ℝ) (z : List Bool) : ℤ :=
  ⌊h z / ε⌋

/-- Unfolding identity for `gridIndex`. -/
theorem gridIndex_def (h : List Bool → ℝ) (ε : ℝ) (z : List Bool) :
    gridIndex h ε z = ⌊h z / ε⌋ := by rfl

/-- Number of generation-`n` particles in the $\varepsilon$-cell indexed by `l : ℤ`. -/
noncomputable def gridCount (h : List Bool → ℝ) (ε : ℝ) (n : ℕ) (l : ℤ) : ℕ :=
  ((binGen n).filter (fun z ↦ ⌊h z / ε⌋ = l)).card

/-- Unfolding identity for `gridCount`. -/
theorem gridCount_def (h : List Bool → ℝ) (ε : ℝ) (n : ℕ) (l : ℤ) :
    gridCount h ε n l = ((binGen n).filter (fun z ↦ ⌊h z / ε⌋ = l)).card := by rfl

/-- `gridCount` expressed in terms of `gridIndex`. -/
theorem gridCount_eq_card_filter_gridIndex (h : List Bool → ℝ) (ε : ℝ) (n : ℕ) (l : ℤ) :
    gridCount h ε n l = ((binGen n).filter (fun z ↦ gridIndex h ε z = l)).card := by rfl

/-- For `0 < ε`, two snapped positions lie strictly within `ε` if and only if their original
positions share the same `gridIndex`. -/
theorem abs_snapToGrid_sub_lt_iff (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε)
    (z y : List Bool) :
    |snapToGrid h ε z - snapToGrid h ε y| < ε ↔ gridIndex h ε z = gridIndex h ε y := by
  rw [snapToGrid_apply, snapToGrid_apply, gridIndex_def, gridIndex_def]
  have hdiff : ε * (((⌊h z / ε⌋ : ℤ) : ℝ) + 1 / 2) - ε * (((⌊h y / ε⌋ : ℤ) : ℝ) + 1 / 2) =
      ε * ((⌊h z / ε⌋ - ⌊h y / ε⌋ : ℤ) : ℝ) := by push_cast; ring
  rw [hdiff, abs_mul, abs_of_pos hε, mul_lt_iff_lt_one_right hε]
  norm_cast
  rw [Int.abs_lt_one_iff, sub_eq_zero]

/-- For `0 < ε`, two snapped positions coincide if and only if they share the same `gridIndex`. -/
theorem snapToGrid_eq_iff (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε) (z y : List Bool) :
    snapToGrid h ε z = snapToGrid h ε y ↔ gridIndex h ε z = gridIndex h ε y := by
  rw [snapToGrid_apply, snapToGrid_apply, gridIndex_def, gridIndex_def]
  constructor
  · intro heq
    have hmul := mul_left_cancel₀ hε.ne' heq
    have hcast : ((⌊h z / ε⌋ : ℤ) : ℝ) = ((⌊h y / ε⌋ : ℤ) : ℝ) := by linarith
    exact Int.cast_injective hcast
  · intro hidx
    rw [hidx]

/-- Particles in the same `gridIndex` cell lie strictly within distance `ε`. -/
theorem abs_sub_lt_of_gridIndex_eq (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε)
    {z y : List Bool} (hidx : gridIndex h ε z = gridIndex h ε y) :
    |h z - h y| < ε := by
  rw [gridIndex_def, gridIndex_def] at hidx
  have hz := Int.floor_eq_iff.mp (rfl : ⌊h z / ε⌋ = ⌊h z / ε⌋)
  have hy := Int.floor_eq_iff.mp hidx.symm
  have hdiv : |h z / ε - h y / ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsub : h z - h y = ε * (h z / ε - h y / ε) := by field_simp [hε.ne']
  rw [hsub, abs_mul, abs_of_pos hε]
  simpa using mul_lt_mul_of_pos_left hdiv hε

/-- For `0 < ε`, `gridIndex h ε z = l` holds if and only if `h z ∈ [ε * l, ε * (l + 1))`. -/
theorem gridIndex_eq_iff_mem_Ico (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : List Bool) (l : ℤ) :
    gridIndex h ε z = l ↔ h z ∈ Set.Ico (ε * l) (ε * (l + 1)) := by
  rw [gridIndex_def, Int.floor_eq_iff, Set.mem_Ico, le_div_iff₀ hε, div_lt_iff₀ hε]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- For `0 < ε`, `gridCount h ε n l` counts generation-`n` particles in `[ε * l, ε * (l + 1))`. -/
theorem gridCount_eq_card_filter_Ico (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε)
    (n : ℕ) (l : ℤ) :
    gridCount h ε n l =
      ((binGen n).filter (fun z ↦ h z ∈ Set.Ico (ε * l) (ε * (l + 1)))).card := by
  rw [gridCount_eq_card_filter_gridIndex]
  congr 1
  refine Finset.filter_congr fun z _ ↦ ?_
  exact gridIndex_eq_iff_mem_Ico h hε z l

/-- When no generation-`n` particle lies on the grid $\varepsilon \mathbb{Z}$, `gridCount h ε n l`
counts the generation-`n` particles in the open interval `Set.Ioo (ε * l) (ε * (l + 1))`. -/
theorem gridCount_eq_card_filter_Ioo {h : List Bool → ℝ} {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : ∀ z ∈ binGen n, h z ∉ Set.range (fun k : ℤ ↦ ε * k)) (l : ℤ) :
    gridCount h ε n l =
      ((binGen n).filter (fun z ↦ h z ∈ Set.Ioo (ε * l) (ε * (l + 1)))).card := by
  rw [gridCount_eq_card_filter_Ico h hε]
  congr 1
  refine Finset.filter_congr fun z hz ↦ ?_
  have hne : h z ≠ ε * l := fun heq ↦ hn z hz ⟨l, heq.symm⟩
  simp only [Set.mem_Ico, Set.mem_Ioo]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 hne.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩

/-- Summing `gridCount` over any finite set `S` covering `(binGen n).image (gridIndex h ε)`
yields `2 ^ n`. -/
theorem sum_gridCount_eq (h : List Bool → ℝ) (ε : ℝ) {n : ℕ} {S : Finset ℤ}
    (hS : (binGen n).image (gridIndex h ε) ⊆ S) :
    ∑ l ∈ S, gridCount h ε n l = 2 ^ n := by
  have hmaps : (binGen n : Set (List Bool)).MapsTo (gridIndex h ε) S :=
    Finset.image_subset_iff.mp hS
  have hcard := Finset.card_eq_sum_card_fiberwise hmaps
  rw [card_binGen] at hcard
  rw [hcard]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [gridCount_eq_card_filter_gridIndex]

/-- Exact collision count of the lattice-snapped configuration `snapToGrid h ε` over any finite
covering set `S` of cell indices. -/
theorem collisionCountAt_snapToGrid (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {S : Finset ℤ} (hS : (binGen n).image (gridIndex h ε) ⊆ S) :
    collisionCountAt (snapToGrid h ε) ε n =
      ∑ l ∈ S, gridCount h ε n l * (gridCount h ε n l - 1) := by
  rw [collisionCountAt_def]
  have hrew : (∑ z ∈ binGen n, ∑ y ∈ binGen n,
        if z ≠ y ∧ |snapToGrid h ε z - snapToGrid h ε y| < ε then 1 else 0) =
      ∑ z ∈ binGen n, ∑ y ∈ binGen n,
        if z ≠ y ∧ gridIndex h ε z = gridIndex h ε y then 1 else 0 := by
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [abs_snapToGrid_sub_lt_iff h hε z y]
  rw [hrew]
  have hpart : ∀ f : List Bool → ℕ,
      ∑ z ∈ binGen n, f z =
        ∑ l ∈ S, ∑ z ∈ (binGen n).filter (fun z ↦ gridIndex h ε z = l), f z := by
    intro f
    have hmaps : (binGen n : Set (List Bool)).MapsTo (gridIndex h ε) S :=
      Finset.image_subset_iff.mp hS
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun z hz ↦ hmaps hz) f
  rw [hpart]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hconst : ∀ z ∈ (binGen n).filter (fun z ↦ gridIndex h ε z = l),
      (∑ y ∈ binGen n, if z ≠ y ∧ gridIndex h ε z = gridIndex h ε y then 1 else 0) =
        gridCount h ε n l - 1 := by
    intro z hz
    obtain ⟨hz_gen, hz_idx⟩ := Finset.mem_filter.mp hz
    have hfilt : (∑ y ∈ binGen n,
          if z ≠ y ∧ gridIndex h ε z = gridIndex h ε y then 1 else 0) =
        (((binGen n).filter (fun y ↦ gridIndex h ε y = l)).erase z).card := by
      conv_lhs => rw [← Finset.card_filter]
      have hset : ((binGen n).filter (fun y ↦ gridIndex h ε y = l)).erase z =
          (binGen n).filter (fun y ↦ z ≠ y ∧ gridIndex h ε z = gridIndex h ε y) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_filter, hz_idx]
        tauto
      rw [hset]
    rw [hfilt, Finset.card_erase_of_mem hz, gridCount_eq_card_filter_gridIndex]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, gridCount_eq_card_filter_gridIndex,
    smul_eq_mul]

/-- Exact collision count of `snapToGrid h ε` summed over the occupied cell indices. -/
theorem collisionCountAt_snapToGrid_image (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    collisionCountAt (snapToGrid h ε) ε n =
      ∑ l ∈ (binGen n).image (gridIndex h ε), gridCount h ε n l * (gridCount h ε n l - 1) :=
  collisionCountAt_snapToGrid h hε n Finset.Subset.rfl

/-- Snapping particles to cell midpoints never increases the generation-`n` collision count. -/
theorem collisionCountAt_snapToGrid_le (h : List Bool → ℝ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    collisionCountAt (snapToGrid h ε) ε n ≤ collisionCountAt h ε n := by
  rw [collisionCountAt_def, collisionCountAt_def]
  refine Finset.sum_le_sum fun z _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    refine ⟨h1.1, abs_sub_lt_of_gridIndex_eq h hε ?_⟩
    exact (abs_snapToGrid_sub_lt_iff h hε z y).mp h1.2
  · exact Nat.zero_le _
  · exact le_rfl

/-- Strict lattice-snapping inequality: if two generation-`n` particles belong to distinct
$\varepsilon$-cells yet lie at distance strictly less than `ε`, then snapping strictly reduces
the collision count. -/
theorem collisionCountAt_snapToGrid_lt {h : List Bool → ℝ} {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hex : ∃ z ∈ binGen n, ∃ y ∈ binGen n, ⌊h z / ε⌋ ≠ ⌊h y / ε⌋ ∧ |h z - h y| < ε) :
    collisionCountAt (snapToGrid h ε) ε n < collisionCountAt h ε n := by
  rcases hex with ⟨z₀, hz₀, y₀, hy₀, hfloor, hdist⟩
  have hne : z₀ ≠ y₀ := by
    rintro rfl
    exact hfloor rfl
  rw [collisionCountAt_def, collisionCountAt_def]
  simp_rw [← Finset.sum_product']
  refine Finset.sum_lt_sum ?_ ?_
  · rintro ⟨z, y⟩ _
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      exact ⟨h1.1, abs_sub_lt_of_gridIndex_eq h hε ((abs_snapToGrid_sub_lt_iff h hε z y).mp h1.2)⟩
    · exact Nat.zero_le _
    · exact le_rfl
  · refine ⟨(z₀, y₀), Finset.mem_product.mpr ⟨hz₀, hy₀⟩, ?_⟩
    split_ifs with h1 h2 h3
    · exfalso
      exact hfloor ((abs_snapToGrid_sub_lt_iff h hε z₀ y₀).mp h1.2)
    · exfalso
      exact hfloor ((abs_snapToGrid_sub_lt_iff h hε z₀ y₀).mp h1.2)
    · exact Nat.zero_lt_one
    · exfalso
      exact h3 ⟨hne, hdist⟩

/-! ### Cauchy–Schwarz bucket inequality and repaired confinement bounds -/

/-- General Cauchy–Schwarz inequality for bucket counts of a map `f : α → β` on `s : Finset α`
into `B : Finset β`. -/
theorem card_sq_le_card_mul_sum_sq_filter {α β : Type*} [DecidableEq β]
    {s : Finset α} {B : Finset β} (f : α → β) (hf : ∀ x ∈ s, f x ∈ B) :
    (s.card : ℝ) ^ 2 ≤ (B.card : ℝ) * ∑ b ∈ B, ((s.filter (f · = b)).card : ℝ) ^ 2 := by
  have hsum : (s.card : ℝ) = ∑ b ∈ B, ((s.filter (fun x ↦ f x = b)).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := f) (s := s) (t := B)
      (fun x hx ↦ hf x hx)
  rw [hsum]
  exact sq_sum_le_card_mul_sum_sq

private lemma natCast_mul_pred (m : ℕ) : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) ^ 2 - (m : ℝ) := by
  cases m with
  | zero => simp
  | succ k => push_cast; ring

/-- Bucket lower bound on `collisionCountAt h ε n` when all generation-`n` particles lie in a
half-open interval of length `ε * B`. -/
theorem collisionCountAt_ge_of_mem_Ico {h : List Bool → ℝ} {a ε : ℝ} (hε : 0 < ε)
    {B : ℕ} (hB : 0 < B) {n : ℕ}
    (hIco : ∀ z ∈ binGen n, h z ∈ Set.Ico a (a + ε * B)) :
    (2 : ℝ) ^ (2 * n) / (B : ℝ) - (2 : ℝ) ^ n ≤ (collisionCountAt h ε n : ℝ) := by
  let g : List Bool → ℝ := fun z ↦ h z - a
  let S : Finset ℤ := Finset.Ico (0 : ℤ) (B : ℤ)
  have hS : (binGen n).image (gridIndex g ε) ⊆ S := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨z, hz, rfl⟩
    obtain ⟨hlo, hhi⟩ := Set.mem_Ico.mp (hIco z hz)
    rw [Finset.mem_Ico, gridIndex_def]
    refine ⟨Int.floor_nonneg.mpr (div_nonneg (sub_nonneg.mpr hlo) hε.le), ?_⟩
    rw [Int.floor_lt]
    have hlt : g z / ε < (B : ℝ) := (div_lt_iff₀ hε).mpr (by dsimp [g]; linarith)
    exact_mod_cast hlt
  have hcol_le : (∑ l ∈ S, gridCount g ε n l * (gridCount g ε n l - 1) : ℕ) ≤
      collisionCountAt h ε n := by
    have h1 := collisionCountAt_snapToGrid g hε n hS
    have h2 := collisionCountAt_snapToGrid_le g hε n
    have h3 : collisionCountAt g ε n = collisionCountAt h ε n := by
      simp [g, sub_eq_add_neg]
    omega
  have hcol_real : (∑ l ∈ S, ((gridCount g ε n l : ℝ) ^ 2 - (gridCount g ε n l : ℝ))) ≤
      (collisionCountAt h ε n : ℝ) := by
    have hcast : ((∑ l ∈ S, gridCount g ε n l * (gridCount g ε n l - 1) : ℕ) : ℝ) ≤
        (collisionCountAt h ε n : ℝ) := Nat.cast_le.mpr hcol_le
    rw [Nat.cast_sum] at hcast
    simpa only [natCast_mul_pred] using hcast
  have hsum_count : ∑ l ∈ S, (gridCount g ε n l : ℝ) = (2 : ℝ) ^ n := by
    have hnat := sum_gridCount_eq g ε hS
    have hcast : ((∑ l ∈ S, gridCount g ε n l : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    simpa [Nat.cast_sum] using hcast
  have hcs := card_sq_le_card_mul_sum_sq_filter (s := binGen n) (B := S) (gridIndex g ε)
    fun z hz ↦ hS (Finset.mem_image_of_mem (gridIndex g ε) hz)
  have hcardS : S.card = B := by simp [S]
  have hcard_bin : ((binGen n).card : ℝ) = (2 : ℝ) ^ n := by rw [card_binGen]; push_cast; rfl
  have hsum_sq : (2 : ℝ) ^ (2 * n) / (B : ℝ) ≤ ∑ l ∈ S, (gridCount g ε n l : ℝ) ^ 2 := by
    rw [hcardS, hcard_bin] at hcs
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    rw [div_le_iff₀ hB_pos, mul_comm _ (B : ℝ)]
    have hpow : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by rw [← pow_mul, mul_comm n 2]
    have hcongr : ∑ l ∈ S, (((binGen n).filter (fun z ↦ gridIndex g ε z = l)).card : ℝ) ^ 2 =
        ∑ l ∈ S, (gridCount g ε n l : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [gridCount_eq_card_filter_gridIndex]
    rw [hpow, hcongr] at hcs
    exact hcs
  rw [Finset.sum_sub_distrib, hsum_count] at hcol_real
  linarith

/-- Bucket lower bound on `collisionCountAt h ε n` when the generation-`n` spatial spread length
satisfies `spreadLength h n < ε * B`. -/
theorem collisionCountAt_ge_of_spreadLength_lt {h : List Bool → ℝ} {ε : ℝ} (hε : 0 < ε)
    {B : ℕ} (hB : 0 < B) {n : ℕ} (hspr : spreadLength h n < ε * B) :
    (2 : ℝ) ^ (2 * n) / (B : ℝ) - (2 : ℝ) ^ n ≤ (collisionCountAt h ε n : ℝ) := by
  let a : ℝ := ((binGen n).image h).min' ((binGen_nonempty n).image h)
  refine collisionCountAt_ge_of_mem_Ico (a := a) hε hB fun z hz ↦ ?_
  have hmem : h z ∈ (binGen n).image h := Finset.mem_image_of_mem h hz
  have hmin : a ≤ h z := Finset.min'_le _ _ hmem
  have hmax : h z ≤ ((binGen n).image h).max' ((binGen_nonempty n).image h) :=
    Finset.le_max' _ _ hmem
  have hlen : ((binGen n).image h).max' ((binGen_nonempty n).image h) - a = spreadLength h n := by
    rw [spreadLength_def]
  exact ⟨hmin, by linarith⟩

private lemma two_pow_flat_natCast {K n : ℕ} (hKn : K ≤ n) :
    ((2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1)) : ℕ) : ℝ) =
      (2 : ℝ) ^ (2 * n) / ((2 ^ K : ℕ) : ℝ) - (2 : ℝ) ^ n := by
  have hsplit : 2 ^ n = 2 ^ K * 2 ^ (n - K) := by
    rw [← pow_add, Nat.add_sub_cancel' hKn]
  have hB_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  rw [Nat.cast_mul, natCast_mul_pred]
  have hn_cast : (2 : ℝ) ^ n = ((2 ^ K : ℕ) : ℝ) * ((2 ^ (n - K) : ℕ) : ℝ) := by
    have hcast : ((2 ^ n : ℕ) : ℝ) = ((2 ^ K * 2 ^ (n - K) : ℕ) : ℝ) :=
      congrArg Nat.cast hsplit
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul] using hcast
  have h2n : (2 : ℝ) ^ (2 * n) = ((2 ^ K : ℕ) : ℝ) ^ 2 * ((2 ^ (n - K) : ℕ) : ℝ) ^ 2 := by
    rw [mul_comm 2 n, pow_mul, hn_cast, mul_pow]
  rw [h2n, hn_cast]
  field_simp [hB_pos.ne']

/-- Repaired `flat.1` (integer form under half-open confinement): if all generation-`n` particles
lie in `[a, a + ε * 2 ^ K)` with `K ≤ n`, then `collisionCountAt h ε n` is at least
`2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1))`. -/
theorem collisionCountAt_ge_flat_of_mem_Ico {h : List Bool → ℝ} {a ε : ℝ} (hε : 0 < ε)
    {K n : ℕ} (hKn : K ≤ n) (hIco : ∀ z ∈ binGen n, h z ∈ Set.Ico a (a + ε * (2 : ℝ) ^ K)) :
    2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1)) ≤ collisionCountAt h ε n := by
  have hreal := collisionCountAt_ge_of_mem_Ico (a := a) hε (B := 2 ^ K) (by positivity)
    (fun z hz ↦ by simpa using hIco z hz)
  rw [← two_pow_flat_natCast hKn] at hreal
  exact Nat.cast_le.mp hreal

/-- Repaired `flat.1` (integer form under strict spread): if `spreadLength h n < ε * 2 ^ K` with
`K ≤ n`, then `collisionCountAt h ε n` is at least `2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1))`. -/
theorem collisionCountAt_ge_flat {h : List Bool → ℝ} {ε : ℝ} (hε : 0 < ε)
    {K n : ℕ} (hKn : K ≤ n) (hspr : spreadLength h n < ε * (2 : ℝ) ^ K) :
    2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1)) ≤ collisionCountAt h ε n := by
  have hreal := collisionCountAt_ge_of_spreadLength_lt hε (B := 2 ^ K) (by positivity)
    (by simpa using hspr)
  rw [← two_pow_flat_natCast hKn] at hreal
  exact Nat.cast_le.mp hreal

private lemma two_pow_flat_real_eq {K n : ℕ} (hKn : K ≤ n) :
    (2 : ℝ) ^ (2 * n - K) * (1 - (2 : ℝ) ^ ((K : ℤ) - n)) =
      (2 : ℝ) ^ (2 * n) / ((2 ^ K : ℕ) : ℝ) - (2 : ℝ) ^ n := by
  have hK2n : K ≤ 2 * n := by omega
  have hpow1 : (2 : ℝ) ^ (2 * n - K) * ((2 ^ K : ℕ) : ℝ) = (2 : ℝ) ^ (2 * n) := by
    push_cast
    rw [← pow_add, Nat.sub_add_cancel hK2n]
  have hpow2 : (2 : ℝ) ^ (2 * n - K) * (2 : ℝ) ^ ((K : ℤ) - n) = (2 : ℝ) ^ n := by
    rw [← zpow_natCast (2 : ℝ) (2 * n - K), ← zpow_add₀ (two_ne_zero)]
    have hexp : ((2 * n - K : ℕ) : ℤ) + ((K : ℤ) - n) = (n : ℤ) := by omega
    rw [hexp, zpow_natCast]
  have hB_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  rw [mul_sub, mul_one, hpow2, sub_left_inj, eq_div_iff hB_pos.ne']
  exact hpow1

/-- Repaired `flat.1` (real form): if `spreadLength h n < ε * 2 ^ K` with `K ≤ n`, then
`(2 : ℝ) ^ (2 * n - K) * (1 - (2 : ℝ) ^ ((K : ℤ) - n)) ≤ (collisionCountAt h ε n : ℝ)`. -/
theorem collisionCountAt_ge_flat_real {h : List Bool → ℝ} {ε : ℝ} (hε : 0 < ε)
    {K n : ℕ} (hKn : K ≤ n) (hspr : spreadLength h n < ε * (2 : ℝ) ^ K) :
    (2 : ℝ) ^ (2 * n - K) * (1 - (2 : ℝ) ^ ((K : ℤ) - n)) ≤ (collisionCountAt h ε n : ℝ) := by
  rw [two_pow_flat_real_eq hKn]
  exact collisionCountAt_ge_of_spreadLength_lt hε (B := 2 ^ K) (by positivity) (by simpa using hspr)

/-- Repulsion cost lower bound under strict generation-`n` confinement `spreadLength h n < ε * 2^K`
with `K ≤ n` and `0 ≤ β`. -/
theorem repulsionCost_ge_flat {h : List Bool → ℝ} {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    {K n : ℕ} (hKn : K ≤ n) (hspr : spreadLength h n < ε * (2 : ℝ) ^ K) :
    β * ((2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1)) : ℕ) : ℝ) ≤ repulsionCost h β ε n := by
  rw [repulsionCost_def]
  have hcol : (2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1)) : ℕ) ≤ totalCollisionTime h ε n :=
    (collisionCountAt_ge_flat hε hKn hspr).trans (collisionCountAt_le_totalCollisionTime h ε le_rfl)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcol) hβ

/-- Repulsion cost lower bound (real exponential form) under strict generation-`n` confinement
`spreadLength h n < ε * 2 ^ K` with `K ≤ n` and `0 ≤ β`. -/
theorem repulsionCost_ge_flat_real {h : List Bool → ℝ} {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε)
    {K n : ℕ} (hKn : K ≤ n) (hspr : spreadLength h n < ε * (2 : ℝ) ^ K) :
    β * ((2 : ℝ) ^ (2 * n - K) * (1 - (2 : ℝ) ^ ((K : ℤ) - n))) ≤ repulsionCost h β ε n := by
  rw [two_pow_flat_real_eq hKn, ← two_pow_flat_natCast hKn]
  exact repulsionCost_ge_flat hβ hε hKn hspr

/-! ### Explicit flat equality witness -/

/-- Explicit flat lattice configuration placing particles at the `2 ^ K` cell midpoints
`a + ε * ((binVal z % 2 ^ K) + 1 / 2)` inside `[a, a + ε * 2 ^ K)`. -/
noncomputable def flatLatticeConfig (a ε : ℝ) (K : ℕ) (z : List Bool) : ℝ :=
  a + ε * (((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2)

/-- Unfolding identity for `flatLatticeConfig`. -/
theorem flatLatticeConfig_def (a ε : ℝ) (K : ℕ) :
    flatLatticeConfig a ε K = fun z ↦ a + ε * (((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2) := by rfl

/-- Pointwise evaluation of `flatLatticeConfig`. -/
@[simp, grind =]
theorem flatLatticeConfig_apply (a ε : ℝ) (K : ℕ) (z : List Bool) :
    flatLatticeConfig a ε K z = a + ε * (((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2) := by rfl

/-- Every particle of `flatLatticeConfig a ε K` lies in the half-open interval
`Set.Ico a (a + ε * 2 ^ K)` when `0 < ε`. -/
theorem flatLatticeConfig_mem_Ico (a : ℝ) {ε : ℝ} (hε : 0 < ε) (K : ℕ) (z : List Bool) :
    flatLatticeConfig a ε K z ∈ Set.Ico a (a + ε * (2 : ℝ) ^ K) := by
  rw [flatLatticeConfig_apply, Set.mem_Ico]
  have hmod : binVal z % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
  have hmod_le : ((binVal z % 2 ^ K : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ K := by
    have hnat : binVal z % 2 ^ K + 1 ≤ 2 ^ K := hmod
    exact_mod_cast hnat
  have hnonneg : (0 : ℝ) ≤ ((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2 := by positivity
  have hlt : ((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2 < (2 : ℝ) ^ K := by linarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- The generation-`n` spatial spread length of `flatLatticeConfig a ε K` is strictly less than
`ε * 2 ^ K` when `0 < ε`. -/
theorem spreadLength_flatLatticeConfig_lt (a : ℝ) {ε : ℝ} (hε : 0 < ε) (K n : ℕ) :
    spreadLength (flatLatticeConfig a ε K) n < ε * (2 : ℝ) ^ K := by
  rcases exists_sub_eq_spreadLength (flatLatticeConfig a ε K) n with ⟨z, _, y, _, hsub⟩
  have hz := flatLatticeConfig_mem_Ico a hε K z
  have hy := flatLatticeConfig_mem_Ico a hε K y
  rw [Set.mem_Ico] at hz hy
  linarith

private lemma card_filter_binVal_mod_eq {K n k : ℕ} (hKn : K ≤ n) (hk : k < 2 ^ K) :
    ((binGen n).filter (fun z ↦ binVal z % 2 ^ K = k)).card = 2 ^ (n - K) := by
  have himg_eq : ((binGen n).filter (fun z ↦ binVal z % 2 ^ K = k)).image binVal =
      (Finset.range (2 ^ n)).filter (fun m ↦ m % 2 ^ K = k) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨z, ⟨hz, hmod⟩, rfl⟩
      rw [mem_binGen_iff] at hz
      refine ⟨?_, hmod⟩
      rw [← hz]
      exact binVal_lt_two_pow z
    · rintro ⟨hm, hmod⟩
      have hm_img : m ∈ (binGen n).image binVal := by
        rw [image_binVal_binGen]
        exact Finset.mem_range.mpr hm
      rcases Finset.mem_image.mp hm_img with ⟨z, hz, rfl⟩
      exact ⟨z, ⟨hz, hmod⟩, rfl⟩
  have hinj : Set.InjOn binVal ((binGen n).filter (fun z ↦ binVal z % 2 ^ K = k)) :=
    (binVal_injOn_binGen n).mono (Finset.filter_subset _ _)
  rw [← Finset.card_image_of_injOn hinj, himg_eq]
  let f : ℕ → ℕ := fun q ↦ q * 2 ^ K + k
  have hrange_eq : (Finset.range (2 ^ (n - K))).image f =
      (Finset.range (2 ^ n)).filter (fun m ↦ m % 2 ^ K = k) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, f]
    have hsplit : 2 ^ n = 2 ^ (n - K) * 2 ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hKn]
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hsplit]
        have h1 : q * 2 ^ K + k < (q + 1) * 2 ^ K := by rw [add_mul, one_mul]; omega
        have h2 : (q + 1) * 2 ^ K ≤ 2 ^ (n - K) * 2 ^ K :=
          Nat.mul_le_mul_right _ hq
        exact lt_of_lt_of_le h1 h2
      · rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        exact Nat.mod_eq_of_lt hk
    · rintro ⟨hm, hmod⟩
      refine ⟨m / 2 ^ K, ?_, ?_⟩
      · rw [hsplit] at hm
        exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr hm
      · rw [← hmod, mul_comm, Nat.div_add_mod]
  have hf_inj : Set.InjOn f (Finset.range (2 ^ (n - K))) := by
    intro q₁ _ q₂ _ hfeq
    have hpos : 0 < 2 ^ K := by positivity
    dsimp [f] at hfeq
    exact Nat.mul_right_cancel hpos (Nat.add_right_cancel hfeq)
  rw [← hrange_eq, Finset.card_image_of_injOn hf_inj, Finset.card_range]

private lemma floor_natCast_add_half (m : ℕ) : ⌊(m : ℝ) + 1 / 2⌋ = (m : ℤ) := by
  have hcast : (m : ℝ) = ((m : ℤ) : ℝ) := by norm_cast
  rw [hcast, Int.floor_eq_iff]
  constructor <;> linarith

/-- Explicit equality witness for repaired `flat.1`: for `K ≤ n` and `0 < ε`,
`flatLatticeConfig a ε K` achieves the minimal collision count
`2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1))`. -/
theorem collisionCountAt_flatLatticeConfig (a : ℝ) {ε : ℝ} (hε : 0 < ε)
    {K n : ℕ} (hKn : K ≤ n) :
    collisionCountAt (flatLatticeConfig a ε K) ε n =
      2 ^ K * (2 ^ (n - K) * (2 ^ (n - K) - 1)) := by
  have hshift : collisionCountAt (flatLatticeConfig a ε K) ε n =
      collisionCountAt (flatLatticeConfig 0 ε K) ε n := by
    have hfun : flatLatticeConfig a ε K = fun z ↦ flatLatticeConfig 0 ε K z + a := by
      ext z
      simp only [flatLatticeConfig_apply, zero_add]
      ring
    rw [hfun, collisionCountAt_add_const]
  rw [hshift]
  have hsnap : flatLatticeConfig 0 ε K = snapToGrid (flatLatticeConfig 0 ε K) ε := by
    ext z
    rw [snapToGrid_apply, flatLatticeConfig_apply, zero_add]
    have hdiv : ε * (((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2) / ε =
        ((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2 := by field_simp [hε.ne']
    have hfloor := floor_natCast_add_half (binVal z % 2 ^ K)
    rw [hdiv, hfloor]
    norm_cast
  let S : Finset ℤ := (Finset.range (2 ^ K)).image Int.ofNat
  have hS : (binGen n).image (gridIndex (flatLatticeConfig 0 ε K) ε) ⊆ S := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨z, _, rfl⟩
    rw [gridIndex_def, flatLatticeConfig_apply, zero_add]
    have hdiv : ε * (((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2) / ε =
        ((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2 := by field_simp [hε.ne']
    have hfloor := floor_natCast_add_half (binVal z % 2 ^ K)
    rw [hdiv, hfloor]
    exact Finset.mem_image.mpr
      ⟨binVal z % 2 ^ K, Finset.mem_range.mpr (Nat.mod_lt _ (by positivity)), rfl⟩
  conv_lhs => rw [hsnap]
  rw [collisionCountAt_snapToGrid (flatLatticeConfig 0 ε K) hε n hS]
  have hS_inj : Set.InjOn Int.ofNat (Finset.range (2 ^ K)) := fun _ _ _ _ h ↦ Int.ofNat.inj h
  rw [Finset.sum_image (fun x _ y _ h ↦ Int.ofNat.inj h)]
  have hterm : ∀ k ∈ Finset.range (2 ^ K),
      gridCount (flatLatticeConfig 0 ε K) ε n (Int.ofNat k) *
          (gridCount (flatLatticeConfig 0 ε K) ε n (Int.ofNat k) - 1) =
        2 ^ (n - K) * (2 ^ (n - K) - 1) := by
    intro k hk
    have hgc : gridCount (flatLatticeConfig 0 ε K) ε n (Int.ofNat k) = 2 ^ (n - K) := by
      rw [gridCount_def]
      have hfil : (binGen n).filter (fun z ↦ ⌊flatLatticeConfig 0 ε K z / ε⌋ = Int.ofNat k) =
          (binGen n).filter (fun z ↦ binVal z % 2 ^ K = k) := by
        refine Finset.filter_congr fun z _ ↦ ?_
        rw [flatLatticeConfig_apply, zero_add]
        have hdiv : ε * (((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2) / ε =
            ((binVal z % 2 ^ K : ℕ) : ℝ) + 1 / 2 := by field_simp [hε.ne']
        have hfloor := floor_natCast_add_half (binVal z % 2 ^ K)
        rw [hdiv, hfloor]
        exact ⟨fun heq ↦ Int.ofNat.inj heq, fun heq ↦ congrArg Int.ofNat heq⟩
      rw [hfil]
      exact card_filter_binVal_mod_eq hKn (Finset.mem_range.mp hk)
    rw [hgc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Centered bucket API -/

/-- Number of generation-`N` particles in the shifted $\varepsilon$-cell
`[m + ε * k, m + ε * (k + 1))` relative to an arbitrary reference point `m : ℝ`. -/
noncomputable def centeredBucketCount (h : List Bool → ℝ) (m ε : ℝ) (N : ℕ) (k : ℤ) : ℕ :=
  gridCount (fun z ↦ h z - m) ε N k

/-- Unfolding identity for `centeredBucketCount`. -/
theorem centeredBucketCount_def (h : List Bool → ℝ) (m ε : ℝ) (N : ℕ) (k : ℤ) :
    centeredBucketCount h m ε N k = gridCount (fun z ↦ h z - m) ε N k := by rfl

/-- `centeredBucketCount` expressed as a filtered cardinality over `binGen N`. -/
theorem centeredBucketCount_eq_card_filter (h : List Bool → ℝ) (m ε : ℝ) (N : ℕ) (k : ℤ) :
    centeredBucketCount h m ε N k =
      ((binGen N).filter (fun z ↦ ⌊(h z - m) / ε⌋ = k)).card := by rfl

/-- For `0 < ε`, `centeredBucketCount h m ε N k` counts generation-`N` particles in
`Set.Ico (m + ε * k) (m + ε * (k + 1))`. -/
theorem centeredBucketCount_eq_card_filter_Ico (h : List Bool → ℝ) (m : ℝ) {ε : ℝ} (hε : 0 < ε)
    (N : ℕ) (k : ℤ) :
    centeredBucketCount h m ε N k =
      ((binGen N).filter (fun z ↦ h z ∈ Set.Ico (m + ε * k) (m + ε * (k + 1)))).card := by
  rw [centeredBucketCount_def, gridCount_eq_card_filter_Ico _ hε]
  congr 1
  refine Finset.filter_congr fun z _ ↦ ?_
  simp only [Set.mem_Ico]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Summing `centeredBucketCount` over any finite set `S` covering all occupied shifted cell
indices equals `2 ^ N`. -/
theorem sum_centeredBucketCount_eq (h : List Bool → ℝ) (m ε : ℝ) {N : ℕ} {S : Finset ℤ}
    (hS : (binGen N).image (gridIndex (fun z ↦ h z - m) ε) ⊆ S) :
    ∑ k ∈ S, centeredBucketCount h m ε N k = 2 ^ N := by
  simpa [centeredBucketCount_def] using sum_gridCount_eq (fun z ↦ h z - m) ε hS

/-- For any finite set `S : Finset ℤ`, the sum of `centeredBucketCount` over `S` is at most
`2 ^ N`. -/
theorem sum_centeredBucketCount_le (h : List Bool → ℝ) (m ε : ℝ) (N : ℕ) (S : Finset ℤ) :
    ∑ k ∈ S, centeredBucketCount h m ε N k ≤ 2 ^ N := by
  let S' : Finset ℤ := S ∪ (binGen N).image (gridIndex (fun z ↦ h z - m) ε)
  have hsub : S ⊆ S' := Finset.subset_union_left
  have hcov : (binGen N).image (gridIndex (fun z ↦ h z - m) ε) ⊆ S' := Finset.subset_union_right
  have hle : ∑ k ∈ S, centeredBucketCount h m ε N k ≤ ∑ k ∈ S', centeredBucketCount h m ε N k :=
    Finset.sum_le_sum_of_subset hsub
  exact hle.trans_eq (sum_centeredBucketCount_eq h m ε hcov)

/-- For any reference point `m : ℝ`, `0 < ε`, and any finite set `S : Finset ℤ`, the centered
bucket collision sum bounds `collisionCountAt h ε N` from below. -/
theorem sum_centeredBucketCount_mul_pred_le_collisionCountAt (h : List Bool → ℝ) (m : ℝ)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) (S : Finset ℤ) :
    ∑ k ∈ S, centeredBucketCount h m ε N k * (centeredBucketCount h m ε N k - 1) ≤
      collisionCountAt h ε N := by
  let g : List Bool → ℝ := fun z ↦ h z - m
  let S' : Finset ℤ := S ∪ (binGen N).image (gridIndex g ε)
  have hcov : (binGen N).image (gridIndex g ε) ⊆ S' := Finset.subset_union_right
  have hle_sum : ∑ k ∈ S, centeredBucketCount h m ε N k * (centeredBucketCount h m ε N k - 1) ≤
      ∑ k ∈ S', gridCount g ε N k * (gridCount g ε N k - 1) := by
    simpa [centeredBucketCount_def, g] using Finset.sum_le_sum_of_subset (f := fun k ↦
      gridCount g ε N k * (gridCount g ε N k - 1)) Finset.subset_union_left
  have hsnap := collisionCountAt_snapToGrid g hε N hcov
  have hgrid := collisionCountAt_snapToGrid_le g hε N
  have hshift : collisionCountAt g ε N = collisionCountAt h ε N := by
    simp [g, sub_eq_add_neg]
  omega

/-- For any reference point `m : ℝ`, `0 ≤ β`, `0 < ε`, and any finite set `S : Finset ℤ`,
`β` times the centered bucket collision sum in `ℝ` bounds `repulsionCost h β ε N` from below. -/
theorem mul_sum_centeredBucketCount_mul_pred_le_repulsionCost (h : List Bool → ℝ) (m : ℝ)
    {β ε : ℝ} (hβ : 0 ≤ β) (hε : 0 < ε) (N : ℕ) (S : Finset ℤ) :
    β * ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) *
        ((centeredBucketCount h m ε N k : ℝ) - 1) ≤ repulsionCost h β ε N := by
  rw [repulsionCost_def]
  have hnat : ∑ k ∈ S, centeredBucketCount h m ε N k * (centeredBucketCount h m ε N k - 1) ≤
      totalCollisionTime h ε N :=
    (sum_centeredBucketCount_mul_pred_le_collisionCountAt h m hε N S).trans
      (collisionCountAt_le_totalCollisionTime h ε le_rfl)
  have hcast : ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) *
      ((centeredBucketCount h m ε N k : ℝ) - 1) ≤ (totalCollisionTime h ε N : ℝ) := by
    have h0 : ((∑ k ∈ S, centeredBucketCount h m ε N k *
        (centeredBucketCount h m ε N k - 1) : ℕ) : ℝ) ≤ (totalCollisionTime h ε N : ℝ) :=
      Nat.cast_le.mpr hnat
    have hsum : ((∑ k ∈ S, centeredBucketCount h m ε N k *
        (centeredBucketCount h m ε N k - 1) : ℕ) : ℝ) =
        ∑ k ∈ S, (centeredBucketCount h m ε N k : ℝ) *
          ((centeredBucketCount h m ε N k : ℝ) - 1) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [natCast_mul_pred]
      ring
    linarith
  exact mul_le_mul_of_nonneg_left hcast hβ

/-- For `0 < ε`, the shifted cell index `gridIndex (fun w ↦ h w - m) ε z` is nonnegative if and
only if `m ≤ h z`. -/
theorem gridIndex_sub_nonneg_iff (h : List Bool → ℝ) (m : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : List Bool) :
    0 ≤ gridIndex (fun w ↦ h w - m) ε z ↔ m ≤ h z := by
  rw [gridIndex_def, Int.floor_nonneg, div_nonneg_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · linarith
    · linarith
  · intro hm
    exact Or.inl ⟨sub_nonneg.mpr hm, hε.le⟩

/-- For `0 < ε`, the shifted cell index `gridIndex (fun w ↦ h w - m) ε z` is strictly negative
if and only if `h z < m`. -/
theorem gridIndex_sub_lt_zero_iff (h : List Bool → ℝ) (m : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : List Bool) :
    gridIndex (fun w ↦ h w - m) ε z < 0 ↔ h z < m := by
  rw [← not_le, gridIndex_sub_nonneg_iff h m hε, not_le]

end Papers.arxiv_2407_15533
