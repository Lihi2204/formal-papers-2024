module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v1), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic

/-!
# Centered Cartesian Grids and Periodic Arithmetic for Parallel MRI

Centered one- and two-dimensional Cartesian grids $\Lambda_M$, subtype carriers `Grid1D M` and
`Grid2D M`, parity specializations, autocalibration signal (ACS) Minkowski difference containment,
centered modular reduction `modCenteredInt` / `toGrid1D` / `toGrid2D` / `subModGrid2D`, canonical
grid embeddings `castGrid1D` / `castGrid2D`, ACS subgrids `acsSubgrid`, and bundled equivalences
with `ZMod N`.

## Main declarations

- **Centered grids**: `Papers.«arxiv-2403.12611».centeredGrid1D`,
  `Papers.«arxiv-2403.12611».centeredGrid2D`, `Papers.«arxiv-2403.12611».Grid1D`,
  `Papers.«arxiv-2403.12611».Grid2D`, `Papers.«arxiv-2403.12611».card_centeredGrid1D`,
  `Papers.«arxiv-2403.12611».card_centeredGrid2D`, `Papers.«arxiv-2403.12611».card_grid1D`,
  `Papers.«arxiv-2403.12611».card_grid2D`, `Papers.«arxiv-2403.12611».sub_mem_centeredGrid2D`,
  `Papers.«arxiv-2403.12611».centeredGrid1D_subset_iff`.
- **Periodic arithmetic and grid inclusions**: `Papers.«arxiv-2403.12611».modCenteredInt`,
  `Papers.«arxiv-2403.12611».toGrid1D`, `Papers.«arxiv-2403.12611».toGrid2D`,
  `Papers.«arxiv-2403.12611».subModGrid2D`, `Papers.«arxiv-2403.12611».castGrid1D`,
  `Papers.«arxiv-2403.12611».castGrid2D`, `Papers.«arxiv-2403.12611».acsSubgrid`,
  `Papers.«arxiv-2403.12611».grid1DEquivZMod`,
  `Papers.«arxiv-2403.12611».grid2DEquivZModProd`,
  `Papers.«arxiv-2403.12611».addShiftGrid2DEquiv`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 2 (`\label{sec1}`) and Section 2.2: centered grids
  $\Lambda_N$, $\Lambda_L$, $\Lambda_M$, $\Lambda_{M+L-1}$, and periodic index arithmetic
  $(\nu - r) \bmod \Lambda_N$.
-/

public section

namespace Papers.arxiv_2403_12611

/-! ### 1. Centered 1D and 2D Cartesian Grids -/

section CenteredGrids

/-- Centered one-dimensional integer grid
$\{-\lfloor M / 2 \rfloor, \dots, \lfloor (M + 1) / 2 \rfloor - 1\}$ of cardinality $M$. -/
def centeredGrid1D (M : ℕ) : Finset ℤ := Finset.Ico (-((M : ℤ) / 2)) (((M : ℤ) + 1) / 2)

lemma centeredGrid1D_def (M : ℕ) :
    centeredGrid1D M = Finset.Ico (-((M : ℤ) / 2)) (((M : ℤ) + 1) / 2) := by rfl

@[simp, grind =] lemma mem_centeredGrid1D {M : ℕ} {x : ℤ} :
    x ∈ centeredGrid1D M ↔ -((M : ℤ) / 2) ≤ x ∧ x < ((M : ℤ) + 1) / 2 := Finset.mem_Ico

@[simp, grind =] lemma centeredGrid1D_zero : centeredGrid1D 0 = ∅ := by simp [centeredGrid1D]

/-- Zero belongs to `centeredGrid1D M` whenever $1 \le M$. -/
theorem zero_mem_centeredGrid1D {M : ℕ} (hM : 1 ≤ M) : (0 : ℤ) ∈ centeredGrid1D M := by
  rw [mem_centeredGrid1D]; omega

/-- Centered two-dimensional integer grid $\Lambda_M = \Lambda_M^{(1)} \times \Lambda_M^{(1)}$. -/
def centeredGrid2D (M : ℕ) : Finset (ℤ × ℤ) := centeredGrid1D M ×ˢ centeredGrid1D M

lemma centeredGrid2D_def (M : ℕ) :
    centeredGrid2D M = centeredGrid1D M ×ˢ centeredGrid1D M := by rfl

@[simp, grind =] lemma mem_centeredGrid2D {M : ℕ} {p : ℤ × ℤ} :
    p ∈ centeredGrid2D M ↔ p.1 ∈ centeredGrid1D M ∧ p.2 ∈ centeredGrid1D M := Finset.mem_product

@[simp, grind =] lemma centeredGrid2D_zero : centeredGrid2D 0 = ∅ := by simp [centeredGrid2D]

/-- The origin $(0, 0)$ belongs to `centeredGrid2D M` whenever $1 \le M$. -/
theorem zero_mem_centeredGrid2D {M : ℕ} (hM : 1 ≤ M) :
    ((0 : ℤ), (0 : ℤ)) ∈ centeredGrid2D M :=
  Finset.mem_product.mpr ⟨zero_mem_centeredGrid1D hM, zero_mem_centeredGrid1D hM⟩

/-- Subtype carrier of the centered one-dimensional integer grid of size $M$. -/
abbrev Grid1D (M : ℕ) : Type := ↥(centeredGrid1D M)

/-- Two-dimensional Cartesian grid carrier `Grid1D M × Grid1D M` of cardinality $M^2$. -/
abbrev Grid2D (M : ℕ) : Type := Grid1D M × Grid1D M

/-- The centered one-dimensional integer grid `centeredGrid1D M` has cardinality $M$. -/
@[simp, grind =] theorem card_centeredGrid1D (M : ℕ) : (centeredGrid1D M).card = M := by
  rw [centeredGrid1D_def, Int.card_Ico]; omega

/-- The centered two-dimensional integer grid `centeredGrid2D M` has cardinality $M^2$. -/
@[simp, grind =] theorem card_centeredGrid2D (M : ℕ) : (centeredGrid2D M).card = M ^ 2 := by
  rw [centeredGrid2D_def, Finset.card_product, card_centeredGrid1D, sq]

/-- The finite type `Grid1D M` has cardinality $M$. -/
theorem card_grid1D (M : ℕ) : Fintype.card (Grid1D M) = M := by simp [Grid1D]

/-- The finite type `Grid2D M` has cardinality $M^2$. -/
theorem card_grid2D (M : ℕ) : Fintype.card (Grid2D M) = M ^ 2 := by simp [Grid2D, sq]

/-- Monotonicity of centered one-dimensional integer grids with respect to grid size. -/
theorem centeredGrid1D_mono {M N : ℕ} (h : M ≤ N) : centeredGrid1D M ⊆ centeredGrid1D N := by
  intro x hx; rw [mem_centeredGrid1D] at hx ⊢; omega

/-- For nonempty centered one-dimensional grids ($1 \le M$), grid inclusion is equivalent to
$M \le N$. -/
theorem centeredGrid1D_subset_iff {M N : ℕ} (hM : 1 ≤ M) :
    centeredGrid1D M ⊆ centeredGrid1D N ↔ M ≤ N := by
  refine ⟨fun hsub ↦ ?_, centeredGrid1D_mono⟩
  have hlo : -((M : ℤ) / 2) ∈ centeredGrid1D M := by rw [mem_centeredGrid1D]; omega
  have hhi : ((M : ℤ) + 1) / 2 - 1 ∈ centeredGrid1D M := by rw [mem_centeredGrid1D]; omega
  have h1 := mem_centeredGrid1D.mp (hsub hlo)
  have h2 := mem_centeredGrid1D.mp (hsub hhi)
  omega

/-- Monotonicity of centered two-dimensional integer grids with respect to grid size. -/
theorem centeredGrid2D_mono {M N : ℕ} (h : M ≤ N) : centeredGrid2D M ⊆ centeredGrid2D N :=
  Finset.product_subset_product (centeredGrid1D_mono h) (centeredGrid1D_mono h)

/-- For $1 \le M$, two-dimensional centered grid inclusion is equivalent to $M \le N$. -/
theorem centeredGrid2D_subset_iff {M N : ℕ} (hM : 1 ≤ M) :
    centeredGrid2D M ⊆ centeredGrid2D N ↔ M ≤ N := by
  refine ⟨fun hsub ↦ ?_, centeredGrid2D_mono⟩
  rw [← centeredGrid1D_subset_iff hM]
  intro x hx
  have hp : (x, (0 : ℤ)) ∈ centeredGrid2D M :=
    mem_centeredGrid2D.mpr ⟨hx, zero_mem_centeredGrid1D hM⟩
  exact (mem_centeredGrid2D.mp (hsub hp)).1

/-- For even grid size $M = 2k$, `centeredGrid1D (2 * k)` is $\{-k, \dots, k - 1\}$. -/
theorem centeredGrid1D_two_mul (k : ℕ) :
    centeredGrid1D (2 * k) = Finset.Ico (-(k : ℤ)) (k : ℤ) := by
  ext x; simp only [mem_centeredGrid1D, Finset.mem_Ico]; omega

/-- For odd grid size $M = 2n + 1$, `centeredGrid1D (2 * n + 1)` is $\{-n, \dots, n\}$. -/
theorem centeredGrid1D_two_mul_add_one (n : ℕ) :
    centeredGrid1D (2 * n + 1) = Finset.Ico (-(n : ℤ)) ((n : ℤ) + 1) := by
  ext x; simp only [mem_centeredGrid1D, Finset.mem_Ico]; omega

/-- For odd grid size $M = 2n + 1$, `centeredGrid1D (2 * n + 1)` equals `Finset.Icc (-n) n`. -/
theorem centeredGrid1D_two_mul_add_one_eq_Icc (n : ℕ) :
    centeredGrid1D (2 * n + 1) = Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  ext x; simp only [mem_centeredGrid1D, Finset.mem_Icc]; omega

/-- For even grid size $M = 2k$, `centeredGrid2D (2 * k)` is $\{-k, \dots, k - 1\}^2$. -/
theorem centeredGrid2D_two_mul (k : ℕ) :
    centeredGrid2D (2 * k) = Finset.Ico (-(k : ℤ)) (k : ℤ) ×ˢ Finset.Ico (-(k : ℤ)) (k : ℤ) := by
  rw [centeredGrid2D_def, centeredGrid1D_two_mul]

/-- For odd grid size $M = 2n + 1$, `centeredGrid2D (2 * n + 1)` is $\{-n, \dots, n\}^2$. -/
theorem centeredGrid2D_two_mul_add_one_eq_Icc (n : ℕ) :
    centeredGrid2D (2 * n + 1) =
      Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ) := by
  rw [centeredGrid2D_def, centeredGrid1D_two_mul_add_one_eq_Icc]

/-- An odd-sized centered one-dimensional grid is symmetric under negation. -/
theorem neg_mem_centeredGrid1D_of_odd {L : ℕ} (hL : Odd L) {x : ℤ} (hx : x ∈ centeredGrid1D L) :
    -x ∈ centeredGrid1D L := by
  rcases hL with ⟨n, rfl⟩
  rw [centeredGrid1D_two_mul_add_one_eq_Icc, Finset.mem_Icc] at hx ⊢; omega

/-- One-dimensional ACS difference containment for odd $L$. -/
theorem sub_mem_centeredGrid1D_of_odd {M L : ℕ} (hL : Odd L)
    {x y : ℤ} (hx : x ∈ centeredGrid1D M) (hy : y ∈ centeredGrid1D L) :
    x - y ∈ centeredGrid1D (M + L - 1) := by
  rcases hL with ⟨n, rfl⟩; rw [mem_centeredGrid1D] at hx hy ⊢; omega

/-- One-dimensional sum containment for odd $L$. -/
theorem add_mem_centeredGrid1D_of_odd {M L : ℕ} (hL : Odd L)
    {x y : ℤ} (hx : x ∈ centeredGrid1D M) (hy : y ∈ centeredGrid1D L) :
    x + y ∈ centeredGrid1D (M + L - 1) := by
  simpa [sub_neg_eq_add] using
    sub_mem_centeredGrid1D_of_odd hL hx (neg_mem_centeredGrid1D_of_odd hL hy)

/-- Two-dimensional ACS difference containment for $L = 2n + 1$: if $\nu \in \Lambda_M$ and
$r \in \Lambda_L$, then $\nu - r \in \Lambda_{M + L - 1}$. -/
theorem sub_mem_centeredGrid2D {M L n : ℕ} (hL : L = 2 * n + 1)
    {ν r : ℤ × ℤ} (hν : ν ∈ centeredGrid2D M) (hr : r ∈ centeredGrid2D L) :
    (ν.1 - r.1, ν.2 - r.2) ∈ centeredGrid2D (M + L - 1) := by
  rw [mem_centeredGrid2D] at hν hr ⊢
  exact ⟨sub_mem_centeredGrid1D_of_odd ⟨n, hL⟩ hν.1 hr.1,
    sub_mem_centeredGrid1D_of_odd ⟨n, hL⟩ hν.2 hr.2⟩

/-- Two-dimensional ACS difference containment for odd $L$. -/
theorem sub_mem_centeredGrid2D_of_odd {M L : ℕ} (hL : Odd L)
    {ν r : ℤ × ℤ} (hν : ν ∈ centeredGrid2D M) (hr : r ∈ centeredGrid2D L) :
    (ν.1 - r.1, ν.2 - r.2) ∈ centeredGrid2D (M + L - 1) := by
  rcases hL with ⟨n, hLn⟩; exact sub_mem_centeredGrid2D hLn hν hr

/-- Two-dimensional sum containment for odd $L$. -/
theorem add_mem_centeredGrid2D_of_odd {M L : ℕ} (hL : Odd L)
    {ν r : ℤ × ℤ} (hν : ν ∈ centeredGrid2D M) (hr : r ∈ centeredGrid2D L) :
    (ν.1 + r.1, ν.2 + r.2) ∈ centeredGrid2D (M + L - 1) := by
  rw [mem_centeredGrid2D] at hν hr ⊢
  exact ⟨add_mem_centeredGrid1D_of_odd hL hν.1 hr.1, add_mem_centeredGrid1D_of_odd hL hν.2 hr.2⟩

end CenteredGrids

/-! ### 2. Periodic Modular Arithmetic, Embeddings, and Equivalences -/

section PeriodicArithmetic

/-- Centered modular reduction of an integer $x$ into `centeredGrid1D N` modulo $N$. -/
def modCenteredInt (N : ℕ) (x : ℤ) : ℤ := (x + (N : ℤ) / 2) % (N : ℤ) - (N : ℤ) / 2

lemma modCenteredInt_def (N : ℕ) (x : ℤ) :
    modCenteredInt N x = (x + (N : ℤ) / 2) % (N : ℤ) - (N : ℤ) / 2 := by rfl

/-- Centered modular reduction modulo a nonzero $N$ always lands in `centeredGrid1D N`. -/
theorem modCenteredInt_mem (N : ℕ) [NeZero N] (x : ℤ) :
    modCenteredInt N x ∈ centeredGrid1D N := by
  have hN : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hnonneg : 0 ≤ (x + (N : ℤ) / 2) % (N : ℤ) := Int.emod_nonneg _ hN.ne'
  have hlt : (x + (N : ℤ) / 2) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN
  rw [mem_centeredGrid1D, modCenteredInt_def]; omega

/-- Centered modular reduction modulo $N$ preserves the congruence class modulo $N$. -/
theorem modCenteredInt_modEq (N : ℕ) (x : ℤ) : modCenteredInt N x ≡ x [ZMOD (N : ℤ)] := by
  rw [modCenteredInt_def]
  simpa using (Int.mod_modEq (x + (N : ℤ) / 2) (N : ℤ)).sub_right ((N : ℤ) / 2)

/-- Centered modular reduction acts as the identity on elements already in `centeredGrid1D N`. -/
@[simp, grind =] theorem modCenteredInt_eq_of_mem {N : ℕ} {x : ℤ}
    (hx : x ∈ centeredGrid1D N) : modCenteredInt N x = x := by
  rw [mem_centeredGrid1D] at hx
  rw [modCenteredInt_def, Int.emod_eq_of_lt (by omega) (by omega)]; omega

/-- Equality of centered modular representatives is congruence modulo $N$. -/
theorem modCenteredInt_eq_iff {N : ℕ} {x y : ℤ} :
    modCenteredInt N x = modCenteredInt N y ↔ x ≡ y [ZMOD (N : ℤ)] := by
  refine ⟨fun h ↦ (modCenteredInt_modEq N x).symm.trans (h ▸ modCenteredInt_modEq N y), fun h ↦ ?_⟩
  have hmod : (x + (N : ℤ) / 2) % (N : ℤ) = (y + (N : ℤ) / 2) % (N : ℤ) :=
    h.add_right ((N : ℤ) / 2)
  rw [modCenteredInt_def, modCenteredInt_def, hmod]

@[simp, grind =] lemma modCenteredInt_idem (N : ℕ) [NeZero N] (x : ℤ) :
    modCenteredInt N (modCenteredInt N x) = modCenteredInt N x :=
  modCenteredInt_eq_of_mem (modCenteredInt_mem N x)

@[grind =] lemma modCenteredInt_coe_grid1D {N : ℕ} (k : Grid1D N) :
    modCenteredInt N (k : ℤ) = (k : ℤ) := modCenteredInt_eq_of_mem k.2

/-- Projection of an integer onto the centered one-dimensional grid `Grid1D N` modulo $N$. -/
def toGrid1D (N : ℕ) [NeZero N] (x : ℤ) : Grid1D N := ⟨modCenteredInt N x, modCenteredInt_mem N x⟩

lemma toGrid1D_def (N : ℕ) [NeZero N] (x : ℤ) :
    toGrid1D N x = ⟨modCenteredInt N x, modCenteredInt_mem N x⟩ := by rfl

@[simp, grind =] lemma coe_toGrid1D (N : ℕ) [NeZero N] (x : ℤ) :
    ((toGrid1D N x : Grid1D N) : ℤ) = modCenteredInt N x := by rfl

@[simp, grind =] lemma toGrid1D_coe {N : ℕ} [NeZero N] (k : Grid1D N) :
    toGrid1D N (k : ℤ) = k := Subtype.ext (modCenteredInt_coe_grid1D k)

/-- Equality in `Grid1D N` after periodic projection is congruence modulo $N$. -/
theorem toGrid1D_eq_iff {N : ℕ} [NeZero N] {x y : ℤ} :
    toGrid1D N x = toGrid1D N y ↔ x ≡ y [ZMOD (N : ℤ)] :=
  Subtype.ext_iff.trans modCenteredInt_eq_iff

lemma coe_toGrid1D_modEq (N : ℕ) [NeZero N] (x : ℤ) :
    ((toGrid1D N x : Grid1D N) : ℤ) ≡ x [ZMOD (N : ℤ)] := modCenteredInt_modEq N x

/-- Coordinatewise periodic projection of $\mathbb{Z} \times \mathbb{Z}$ onto `Grid2D N`. -/
def toGrid2D (N : ℕ) [NeZero N] (p : ℤ × ℤ) : Grid2D N := (toGrid1D N p.1, toGrid1D N p.2)

lemma toGrid2D_def (N : ℕ) [NeZero N] (p : ℤ × ℤ) :
    toGrid2D N p = (toGrid1D N p.1, toGrid1D N p.2) := by rfl

@[simp, grind =] lemma toGrid2D_fst (N : ℕ) [NeZero N] (p : ℤ × ℤ) :
    (toGrid2D N p).1 = toGrid1D N p.1 := by rfl

@[simp, grind =] lemma toGrid2D_snd (N : ℕ) [NeZero N] (p : ℤ × ℤ) :
    (toGrid2D N p).2 = toGrid1D N p.2 := by rfl

@[simp, grind =] lemma toGrid2D_coe {N : ℕ} [NeZero N] (ν : Grid2D N) :
    toGrid2D N ((ν.1 : ℤ), (ν.2 : ℤ)) = ν := Prod.ext (toGrid1D_coe ν.1) (toGrid1D_coe ν.2)

/-- Equality in `Grid2D N` after periodic projection is coordinatewise congruence modulo $N$. -/
theorem toGrid2D_eq_iff {N : ℕ} [NeZero N] {p q : ℤ × ℤ} :
    toGrid2D N p = toGrid2D N q ↔ p.1 ≡ q.1 [ZMOD (N : ℤ)] ∧ p.2 ≡ q.2 [ZMOD (N : ℤ)] := by
  rw [Prod.ext_iff, toGrid2D_fst, toGrid2D_fst, toGrid2D_snd, toGrid2D_snd,
    toGrid1D_eq_iff, toGrid1D_eq_iff]

/-- Periodic grid difference $(\nu - r) \bmod \Lambda_N$ inside `Grid2D N`. -/
def subModGrid2D (N : ℕ) [NeZero N] {M L : ℕ} (ν : Grid2D M) (r : Grid2D L) : Grid2D N :=
  toGrid2D N ((ν.1 : ℤ) - (r.1 : ℤ), (ν.2 : ℤ) - (r.2 : ℤ))

lemma subModGrid2D_def (N : ℕ) [NeZero N] {M L : ℕ} (ν : Grid2D M) (r : Grid2D L) :
    subModGrid2D N ν r = toGrid2D N ((ν.1 : ℤ) - (r.1 : ℤ), (ν.2 : ℤ) - (r.2 : ℤ)) := by rfl

@[simp, grind =] lemma subModGrid2D_fst (N : ℕ) [NeZero N] {M L : ℕ} (ν : Grid2D M)
    (r : Grid2D L) :
    (subModGrid2D N ν r).1 = toGrid1D N ((ν.1 : ℤ) - (r.1 : ℤ)) := by rfl

@[simp, grind =] lemma subModGrid2D_snd (N : ℕ) [NeZero N] {M L : ℕ} (ν : Grid2D M)
    (r : Grid2D L) :
    (subModGrid2D N ν r).2 = toGrid1D N ((ν.2 : ℤ) - (r.2 : ℤ)) := by rfl

lemma coe_fst_subModGrid2D_modEq (N : ℕ) [NeZero N] {M L : ℕ} (ν : Grid2D M) (r : Grid2D L) :
    ((subModGrid2D N ν r).1 : ℤ) ≡ (ν.1 : ℤ) - (r.1 : ℤ) [ZMOD (N : ℤ)] :=
  modCenteredInt_modEq N ((ν.1 : ℤ) - (r.1 : ℤ))

lemma coe_snd_subModGrid2D_modEq (N : ℕ) [NeZero N] {M L : ℕ} (ν : Grid2D M) (r : Grid2D L) :
    ((subModGrid2D N ν r).2 : ℤ) ≡ (ν.2 : ℤ) - (r.2 : ℤ) [ZMOD (N : ℤ)] :=
  modCenteredInt_modEq N ((ν.2 : ℤ) - (r.2 : ℤ))

@[simp, grind =] lemma subModGrid2D_self_cancel (N : ℕ) [NeZero N] (ν r : Grid2D N) :
    subModGrid2D N ν (subModGrid2D N ν r) = r := by
  apply Prod.ext
  · rw [subModGrid2D_fst, ← toGrid1D_coe (N := N) r.1, toGrid1D_eq_iff]
    simpa using (Int.ModEq.refl (ν.1 : ℤ)).sub (coe_fst_subModGrid2D_modEq N ν r)
  · rw [subModGrid2D_snd, ← toGrid1D_coe (N := N) r.2, toGrid1D_eq_iff]
    simpa using (Int.ModEq.refl (ν.2 : ℤ)).sub (coe_snd_subModGrid2D_modEq N ν r)

@[simp] lemma subModGrid2D_toGrid2D_left (N : ℕ) [NeZero N] {M L : ℕ}
    (ν : Grid2D M) (r : Grid2D L) :
    subModGrid2D N (toGrid2D N ((ν.1 : ℤ), (ν.2 : ℤ))) r = subModGrid2D N ν r := by
  rw [subModGrid2D_def, subModGrid2D_def, toGrid2D_eq_iff]
  exact ⟨(coe_toGrid1D_modEq N (ν.1 : ℤ)).sub_right (r.1 : ℤ),
    (coe_toGrid1D_modEq N (ν.2 : ℤ)).sub_right (r.2 : ℤ)⟩

/-- Canonical inclusion of `Grid1D L` into `Grid1D N` when $L \le N$. -/
def castGrid1D {L N : ℕ} (h : L ≤ N) (r : Grid1D L) : Grid1D N := ⟨r.1, centeredGrid1D_mono h r.2⟩

lemma castGrid1D_def {L N : ℕ} (h : L ≤ N) (r : Grid1D L) :
    castGrid1D h r = ⟨r.1, centeredGrid1D_mono h r.2⟩ := by rfl

@[simp, grind =] lemma coe_castGrid1D {L N : ℕ} (h : L ≤ N) (r : Grid1D L) :
    ((castGrid1D h r : Grid1D N) : ℤ) = (r : ℤ) := by rfl

/-- Inclusion of `Grid1D L` into `Grid1D N` is injective. -/
theorem castGrid1D_injective {L N : ℕ} (h : L ≤ N) : Function.Injective (castGrid1D h) :=
  fun _ _ hrs ↦ Subtype.ext (congrArg (fun x : Grid1D N ↦ (x : ℤ)) hrs)

@[simp, grind =] lemma castGrid1D_inj {L N : ℕ} {h : L ≤ N} {r s : Grid1D L} :
    castGrid1D h r = castGrid1D h s ↔ r = s := (castGrid1D_injective h).eq_iff

@[simp] lemma castGrid1D_rfl {N : ℕ} (r : Grid1D N) : castGrid1D (le_refl N) r = r := by rfl

@[simp] lemma toGrid1D_coe_of_le {L N : ℕ} [NeZero N] (h : L ≤ N) (r : Grid1D L) :
    toGrid1D N (r : ℤ) = castGrid1D h r :=
  Subtype.ext (modCenteredInt_eq_of_mem (centeredGrid1D_mono h r.2))

/-- Canonical coordinatewise inclusion of `Grid2D L` into `Grid2D N` when $L \le N$. -/
def castGrid2D {L N : ℕ} (h : L ≤ N) (r : Grid2D L) : Grid2D N :=
  (castGrid1D h r.1, castGrid1D h r.2)

lemma castGrid2D_def {L N : ℕ} (h : L ≤ N) (r : Grid2D L) :
    castGrid2D h r = (castGrid1D h r.1, castGrid1D h r.2) := by rfl

@[simp, grind =] lemma castGrid2D_fst {L N : ℕ} (h : L ≤ N) (r : Grid2D L) :
    (castGrid2D h r).1 = castGrid1D h r.1 := by rfl

@[simp, grind =] lemma castGrid2D_snd {L N : ℕ} (h : L ≤ N) (r : Grid2D L) :
    (castGrid2D h r).2 = castGrid1D h r.2 := by rfl

/-- Inclusion of `Grid2D L` into `Grid2D N` is injective. -/
theorem castGrid2D_injective {L N : ℕ} (h : L ≤ N) : Function.Injective (castGrid2D h) :=
  fun _ _ hrs ↦ Prod.ext (castGrid1D_injective h (congrArg Prod.fst hrs))
    (castGrid1D_injective h (congrArg Prod.snd hrs))

@[simp, grind =] lemma castGrid2D_inj {L N : ℕ} {h : L ≤ N} {r s : Grid2D L} :
    castGrid2D h r = castGrid2D h s ↔ r = s := (castGrid2D_injective h).eq_iff

@[simp] lemma castGrid2D_rfl {N : ℕ} (r : Grid2D N) : castGrid2D (le_refl N) r = r := by rfl

@[simp] lemma subModGrid2D_castGrid2D_left (N : ℕ) [NeZero N] {M M' L : ℕ} (h : M ≤ M')
    (ν : Grid2D M) (r : Grid2D L) :
    subModGrid2D N (castGrid2D h ν) r = subModGrid2D N ν r := by rfl

/-- Centered subgrid $\Lambda_M \cap \Lambda_N$ viewed as a `Finset` of `Grid2D N`. -/
def acsSubgrid (N M : ℕ) : Finset (Grid2D N) :=
  Finset.univ.filter fun ν ↦ ((ν.1 : ℤ), (ν.2 : ℤ)) ∈ centeredGrid2D M

lemma acsSubgrid_def (N M : ℕ) :
    acsSubgrid N M = Finset.univ.filter fun ν ↦ ((ν.1 : ℤ), (ν.2 : ℤ)) ∈ centeredGrid2D M := by rfl

@[simp, grind =] lemma mem_acsSubgrid {N M : ℕ} {ν : Grid2D N} :
    ν ∈ acsSubgrid N M ↔ ((ν.1 : ℤ), (ν.2 : ℤ)) ∈ centeredGrid2D M := by simp [acsSubgrid]

/-- Monotonicity of `acsSubgrid N M` in the subgrid width $M$. -/
theorem acsSubgrid_mono {N M₁ M₂ : ℕ} (h : M₁ ≤ M₂) : acsSubgrid N M₁ ⊆ acsSubgrid N M₂ := by
  intro ν hν; rw [mem_acsSubgrid] at hν ⊢; exact centeredGrid2D_mono h hν

@[simp, grind =] lemma acsSubgrid_self (N : ℕ) : acsSubgrid N N = Finset.univ := by
  ext ν; simp [ν.1.2, ν.2.2]

lemma castGrid2D_mem_acsSubgrid {L N : ℕ} (h : L ≤ N) (r : Grid2D L) :
    castGrid2D h r ∈ acsSubgrid N L := by simp [r.1.2, r.2.2]

/-- When $L$ is odd and $M + L - 1 \le N$, periodic subtraction `subModGrid2D N ν r` on
$\Lambda_M \times \Lambda_L$ does not wrap modulo $N$. -/
theorem coe_subModGrid2D_eq_of_odd {N M L : ℕ} [NeZero N]
    (hL : Odd L) (hMLN : M + L - 1 ≤ N) (ν : Grid2D M) (r : Grid2D L) :
    (((subModGrid2D N ν r).1 : ℤ), ((subModGrid2D N ν r).2 : ℤ)) =
      ((ν.1 : ℤ) - (r.1 : ℤ), (ν.2 : ℤ) - (r.2 : ℤ)) := by
  have hν : ((ν.1 : ℤ), (ν.2 : ℤ)) ∈ centeredGrid2D M := Finset.mem_product.mpr ⟨ν.1.2, ν.2.2⟩
  have hr : ((r.1 : ℤ), (r.2 : ℤ)) ∈ centeredGrid2D L := Finset.mem_product.mpr ⟨r.1.2, r.2.2⟩
  have hmem := centeredGrid2D_mono hMLN (sub_mem_centeredGrid2D_of_odd hL hν hr)
  rw [mem_centeredGrid2D] at hmem
  exact Prod.ext (modCenteredInt_eq_of_mem hmem.1) (modCenteredInt_eq_of_mem hmem.2)

/-- When $L$ is odd and $M + L - 1 \le N$, `subModGrid2D N ν r` belongs to
`acsSubgrid N (M + L - 1)`. -/
theorem subModGrid2D_mem_acsSubgrid {N M L : ℕ} [NeZero N]
    (hL : Odd L) (hMLN : M + L - 1 ≤ N) (ν : Grid2D M) (r : Grid2D L) :
    subModGrid2D N ν r ∈ acsSubgrid N (M + L - 1) := by
  have hν : ((ν.1 : ℤ), (ν.2 : ℤ)) ∈ centeredGrid2D M := Finset.mem_product.mpr ⟨ν.1.2, ν.2.2⟩
  have hr : ((r.1 : ℤ), (r.2 : ℤ)) ∈ centeredGrid2D L := Finset.mem_product.mpr ⟨r.1.2, r.2.2⟩
  rw [mem_acsSubgrid, coe_subModGrid2D_eq_of_odd hL hMLN ν r]
  exact sub_mem_centeredGrid2D_of_odd hL hν hr

/-- Canonical equivalence between `Grid1D N` and `ZMod N` via integer residue classes. -/
def grid1DEquivZMod (N : ℕ) [NeZero N] : Grid1D N ≃ ZMod N where
  toFun k := ((k : ℤ) : ZMod N)
  invFun z := toGrid1D N (z.val : ℤ)
  left_inv k := by
    rw [← toGrid1D_coe (N := N) k, toGrid1D_eq_iff, ← ZMod.intCast_eq_intCast_iff]; simp
  right_inv z := by
    dsimp only; rw [coe_toGrid1D]
    simpa using (ZMod.intCast_eq_intCast_iff _ _ N).mpr (modCenteredInt_modEq N (z.val : ℤ))

lemma grid1DEquivZMod_def (N : ℕ) [NeZero N] :
    (grid1DEquivZMod N : Grid1D N → ZMod N) = fun k : Grid1D N ↦ ((k : ℤ) : ZMod N) := by rfl

@[simp, grind =] lemma grid1DEquivZMod_apply (N : ℕ) [NeZero N] (k : Grid1D N) :
    grid1DEquivZMod N k = ((k : ℤ) : ZMod N) := by rfl

@[simp, grind =] lemma grid1DEquivZMod_symm_apply (N : ℕ) [NeZero N] (z : ZMod N) :
    (grid1DEquivZMod N).symm z = toGrid1D N (z.val : ℤ) := by rfl

@[simp, grind =] lemma intCast_modCenteredInt (N : ℕ) (x : ℤ) :
    (modCenteredInt N x : ZMod N) = (x : ZMod N) :=
  (ZMod.intCast_eq_intCast_iff _ _ N).mpr (modCenteredInt_modEq N x)

lemma grid1DEquivZMod_toGrid1D (N : ℕ) [NeZero N] (x : ℤ) :
    grid1DEquivZMod N (toGrid1D N x) = (x : ZMod N) := by simp

@[grind =] lemma grid1DEquivZMod_symm_intCast (N : ℕ) [NeZero N] (x : ℤ) :
    (grid1DEquivZMod N).symm (x : ZMod N) = toGrid1D N x := by
  apply (grid1DEquivZMod N).injective; simp

/-- Canonical equivalence between `Grid2D N` and `ZMod N × ZMod N`. -/
def grid2DEquivZModProd (N : ℕ) [NeZero N] : Grid2D N ≃ ZMod N × ZMod N :=
  Equiv.prodCongr (grid1DEquivZMod N) (grid1DEquivZMod N)

lemma grid2DEquivZModProd_def (N : ℕ) [NeZero N] :
    grid2DEquivZModProd N = Equiv.prodCongr (grid1DEquivZMod N) (grid1DEquivZMod N) := by rfl

@[simp, grind =] lemma grid2DEquivZModProd_apply (N : ℕ) [NeZero N] (ν : Grid2D N) :
    grid2DEquivZModProd N ν = (grid1DEquivZMod N ν.1, grid1DEquivZMod N ν.2) := by rfl

@[simp, grind =] lemma grid2DEquivZModProd_symm_apply (N : ℕ) [NeZero N] (z : ZMod N × ZMod N) :
    (grid2DEquivZModProd N).symm z =
      ((grid1DEquivZMod N).symm z.1, (grid1DEquivZMod N).symm z.2) := by rfl

lemma grid2DEquivZModProd_toGrid2D (N : ℕ) [NeZero N] (p : ℤ × ℤ) :
    grid2DEquivZModProd N (toGrid2D N p) = ((p.1 : ZMod N), (p.2 : ZMod N)) := by
  simp [toGrid2D_def]

/-- Periodic translation equivalence $\nu \mapsto (\nu + s) \bmod \Lambda_N$ on `Grid2D N`. -/
def addShiftGrid2DEquiv (N : ℕ) [NeZero N] (s : ℤ × ℤ) : Grid2D N ≃ Grid2D N where
  toFun ν := toGrid2D N ((ν.1 : ℤ) + s.1, (ν.2 : ℤ) + s.2)
  invFun ν := toGrid2D N ((ν.1 : ℤ) - s.1, (ν.2 : ℤ) - s.2)
  left_inv ν := by
    rw [← toGrid2D_coe (N := N) ν, toGrid2D_eq_iff]
    exact ⟨by simpa using (coe_toGrid1D_modEq N ((ν.1 : ℤ) + s.1)).sub_right s.1,
      by simpa using (coe_toGrid1D_modEq N ((ν.2 : ℤ) + s.2)).sub_right s.2⟩
  right_inv ν := by
    rw [← toGrid2D_coe (N := N) ν, toGrid2D_eq_iff]
    exact ⟨by simpa using (coe_toGrid1D_modEq N ((ν.1 : ℤ) - s.1)).add_right s.1,
      by simpa using (coe_toGrid1D_modEq N ((ν.2 : ℤ) - s.2)).add_right s.2⟩

lemma addShiftGrid2DEquiv_def (N : ℕ) [NeZero N] (s : ℤ × ℤ) :
    (addShiftGrid2DEquiv N s : Grid2D N → Grid2D N) =
      fun ν ↦ toGrid2D N ((ν.1 : ℤ) + s.1, (ν.2 : ℤ) + s.2) := by rfl

@[simp, grind =] lemma addShiftGrid2DEquiv_apply (N : ℕ) [NeZero N] (s : ℤ × ℤ) (ν : Grid2D N) :
    addShiftGrid2DEquiv N s ν = toGrid2D N ((ν.1 : ℤ) + s.1, (ν.2 : ℤ) + s.2) := by rfl

@[simp, grind =] lemma addShiftGrid2DEquiv_symm_apply (N : ℕ) [NeZero N]
    (s : ℤ × ℤ) (ν : Grid2D N) :
    (addShiftGrid2DEquiv N s).symm ν = toGrid2D N ((ν.1 : ℤ) - s.1, (ν.2 : ℤ) - s.2) := by rfl

@[simp] lemma addShiftGrid2DEquiv_zero (N : ℕ) [NeZero N] :
    addShiftGrid2DEquiv N (0, 0) = Equiv.refl (Grid2D N) := by ext ν <;> simp

end PeriodicArithmetic

end Papers.arxiv_2403_12611
