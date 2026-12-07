module

public import Papers.arxiv_2408_01913.BlockEnlargement
public import Papers.arxiv_2408_01913.Parameters
public import Papers.arxiv_2408_01913.SchurAnalytic

/-!
# Multiscale Data Hierarchy, `s`-Goodness, and Statement 4.1

Formalizes the multiscale data hierarchy across all scales `s : ℕ`, centered block templates and
their integer-lattice realizations, positive and negative resonant sets `Q_s^±` and `Q̃_s^±`,
proximity and separated regimes `(C2)_s` and `(C1)_s`, multiscale `s`-goodness, the multiscale
invariants `(a)_s`–`(f)_s` of Statement 4.1, scale-prefix congruence `ScaleHierarchy.AgreesUpTo`,
and the inductive limit constructor `exists_scaleHierarchy_of_step` assembling an infinite
hierarchy from a single-step extension.

## Main declarations

- **Lattice shifts and template blocks**: `cumShift`, `halfVec`, `halfIntNeighborhood`,
  `intBlockOfTemplate`, `card_intBlockOfTemplate`, `diam_intBlockOfTemplate`.
- **Multiscale hierarchy and resonant sets**: `ScaleHierarchy`, `ScaleHierarchy.base`,
  `ScaleHierarchy.updateAt`, `omegaBlock`, `omegaTildeBlock`, `coreBlock`, `zetaSeq`,
  `zetaTildeSeq`, `QPlus`, `QMinus`, `QSet`, `QtildePlus`, `QtildeMinus`, `QtildeSet`,
  `IsCaseC2At`, `IsCaseC1At`.
- **Multiscale `s`-goodness and Statement 4.1 invariants**: `IsGoodAtScale`,
  `isGoodAtScale_zero_iff_zeroGoodSet`, `goodResonantSup`, `templateSchurMat`, `ScalePropA`,
  `ScalePropB`, `ScalePropC`, `ScalePropD`, `ScalePropE`, `ScalePropF`, `SatisfiesPAtScale`.
- **Prefix agreement and inductive limit**: `ScaleHierarchy.AgreesUpTo`, `IsGoodAtScale.congr`,
  `SatisfiesPAtScale.congr`, `exists_scaleHierarchy_of_step`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v2`), Section 4 (Statement `\ref{state}`,
`(\mathbf{a})_s`–`(\mathbf{f})_s`, and `s`-goodness, lines 634–785) of Yunfeng Shi and Li Wen,
*Green's function estimates for quasi-periodic operators on `ℤ^d` with power-law long-range
hopping* (`arXiv:2408.01913v2`).

## Formalization notes

1. Line 691 writes `\Lambda_{N_s^3}(\bm k) \subset \Omega_{\bm k}^s \subset
   \Lambda_{N_s^3 + 50 N_{s-1}^5}(\bm k)` in Case `(\mathbf{C2})_{s-1}`, whereas lines 1008 and
   1975 construct `\Omega_{\bm k}^s` with inner radius `100 N_s^3`; `ScalePropA.caseC2` uses
   radius `100 N_s^3` (disproved for `N_s^3 + 50 N_{s-1}^5` by
   `errata_c2_inner_box_counterexample` in `ScaleBlocks.lean`).
2. Lines 226 and 766 omit a floor of `1` in the `s`-good supremum over
   `\{\bm k \in P_s : \tilde{\Omega}_{\bm k}^s \subset \Lambda\}`; `ScalePropE.good_set` uses
   `max 1 (goodResonantSup H ω θ s Λ)` (disproved without `max 1` by
   `errata_empty_sup_sGood_counterexample` in `ScaleBlocks.lean`).
-/

public section
noncomputable section

namespace Papers.arxiv_2408_01913

open Complex Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Multiscale Data, Integer Blocks, `s`-Goodness, and Statement 4.1 -/

section ScaleDefs
variable {d : ℕ}

/-- Cumulative integer shift `∑_{i=0}^{s-1} l_i` up to scale `s`. -/
@[expose] def cumShift (l_seq : ℕ → (Fin d → ℤ)) (s : ℕ) : Fin d → ℤ :=
  ∑ i ∈ Finset.range s, l_seq i

theorem cumShift_def (l_seq : ℕ → (Fin d → ℤ)) (s : ℕ) :
    cumShift l_seq s = ∑ i ∈ Finset.range s, l_seq i := rfl

@[simp, grind =] theorem cumShift_zero (l_seq : ℕ → (Fin d → ℤ)) : cumShift l_seq 0 = 0 := by
  simp [cumShift]

@[simp, grind =] theorem cumShift_succ (l_seq : ℕ → (Fin d → ℤ)) (s : ℕ) :
    cumShift l_seq (s + 1) = cumShift l_seq s + l_seq s := Finset.sum_range_succ l_seq s

/-- At scale `1`, `cumShift l_seq 1` equals `l_seq 0`. -/
theorem cumShift_one (l_seq : ℕ → (Fin d → ℤ)) : cumShift l_seq 1 = l_seq 0 := by simp

/-- Half-integer embedding `L ↦ L / 2` from `ℤ^d` into `ℝ^d`. -/
@[expose] def halfVec (L : Fin d → ℤ) : Fin d → ℝ := fun i ↦ (L i : ℝ) / 2

theorem halfVec_def (L : Fin d → ℤ) : halfVec L = fun i ↦ (L i : ℝ) / 2 := rfl

@[simp, grind =] theorem halfVec_apply (L : Fin d → ℤ) (i : Fin d) :
    halfVec L i = (L i : ℝ) / 2 := rfl

@[simp] theorem halfVec_zero : halfVec (0 : Fin d → ℤ) = 0 := by ext i; simp

/-- Additivity of `halfVec` on `ℤ^d`. -/
theorem halfVec_add (L₁ L₂ : Fin d → ℤ) : halfVec (L₁ + L₂) = halfVec L₁ + halfVec L₂ := by
  ext i; simp only [halfVec_apply, Pi.add_apply, Int.cast_add]; ring

/-- Negation equivariance of `halfVec` on `ℤ^d`. -/
theorem halfVec_neg (L : Fin d → ℤ) : halfVec (-L) = -halfVec L := by
  ext i; simp only [halfVec_apply, Pi.neg_apply, Int.cast_neg]; ring

/-- The `ℓ^∞` norm of `intToReal L` equals `‖L‖`. -/
theorem norm_intToReal (L : Fin d → ℤ) : ‖intToReal L‖ = ‖L‖ := by
  simpa [show intToReal (0 : Fin d → ℤ) = 0 by ext; simp] using norm_intToReal_sub L 0

/-- The `ℓ^∞` norm of `halfVec L` equals `‖L‖ / 2`. -/
theorem norm_halfVec (L : Fin d → ℤ) : ‖halfVec L‖ = ‖L‖ / 2 := by
  rw [show halfVec L = (1 / 2 : ℝ) • intToReal L by ext i; simp [intToReal_apply]; ring,
    norm_smul, Real.norm_of_nonneg (by norm_num), norm_intToReal]; ring

theorem mem_shiftedLattice_iff_halfVec {L : Fin d → ℤ} {k : Fin d → ℝ} :
    k ∈ shiftedLattice L ↔ ∃ m : Fin d → ℤ, k = intToReal m + halfVec L := by
  rw [mem_shiftedLattice]; simp [intToReal_def]; rfl

/-- The half-integer shift `halfVec L` belongs to `shiftedLattice L`. -/
theorem halfVec_mem_shiftedLattice (L : Fin d → ℤ) : halfVec L ∈ shiftedLattice L :=
  mem_shiftedLattice_iff_halfVec.mpr ⟨0, by ext i; simp⟩

/-- `shiftedLattice L` is symmetric under negation. -/
theorem neg_mem_shiftedLattice {L : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ shiftedLattice L) :
    -x ∈ shiftedLattice L := by
  obtain ⟨m, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hx
  exact mem_shiftedLattice_iff_halfVec.mpr ⟨-m - L, by ext i; simp [intToReal_apply]; ring⟩

/-- `shiftedLattice L` is closed under adding integer vectors `intToReal m`. -/
theorem add_intToReal_mem_shiftedLattice {L : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) (m : Fin d → ℤ) : x + intToReal m ∈ shiftedLattice L := by
  obtain ⟨m₀, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hx
  exact mem_shiftedLattice_iff_halfVec.mpr ⟨m₀ + m, by ext i; simp [intToReal_apply]; ring⟩

/-- `shiftedLattice L` is closed under subtracting integer vectors `intToReal m`. -/
theorem sub_intToReal_mem_shiftedLattice {L : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) (m : Fin d → ℤ) : x - intToReal m ∈ shiftedLattice L := by
  rw [sub_eq_add_neg, show -intToReal m = intToReal (-m) by ext i; simp]
  exact add_intToReal_mem_shiftedLattice hx (-m)

/-- For `k ∈ shiftedLattice L` and `n ∈ ℤ^d`, `intToReal n - k` lies in `shiftedLattice L`. -/
theorem intToReal_sub_mem_shiftedLattice {L : Fin d → ℤ} {k : Fin d → ℝ}
    (hk : k ∈ shiftedLattice L) (n : Fin d → ℤ) : intToReal n - k ∈ shiftedLattice L := by
  obtain ⟨m, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hk
  exact mem_shiftedLattice_iff_halfVec.mpr ⟨n - m - L, by ext i; simp [intToReal_apply]; ring⟩

/-- The sum of any two elements of `shiftedLattice L` is an integer vector `intToReal n`. -/
theorem exists_intToReal_eq_add_of_mem_shiftedLattice {L : Fin d → ℤ} {x k : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) (hk : k ∈ shiftedLattice L) :
    ∃ n : Fin d → ℤ, intToReal n = x + k := by
  obtain ⟨m₁, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hx
  obtain ⟨m₂, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hk
  exact ⟨m₁ + m₂ + L, by ext i; simp [intToReal_apply]; ring⟩

/-- The difference of any two elements of `shiftedLattice L` is an integer vector `intToReal l`. -/
theorem exists_intToReal_eq_sub_of_mem_shiftedLattice {L : Fin d → ℤ} {x y : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) (hy : y ∈ shiftedLattice L) :
    ∃ l : Fin d → ℤ, intToReal l = x - y := by
  obtain ⟨m₁, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hx
  obtain ⟨m₂, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hy
  exact ⟨m₁ - m₂, by ext i; simp [intToReal_apply]⟩

/-- Adding `halfVec l` maps `shiftedLattice L` into `shiftedLattice (L + l)`. -/
theorem add_halfVec_mem_shiftedLattice {L l : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) : x + halfVec l ∈ shiftedLattice (L + l) := by
  obtain ⟨m, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hx
  exact mem_shiftedLattice_iff_halfVec.mpr ⟨m, by ext i; simp; ring⟩

/-- Subtracting `halfVec l` maps `shiftedLattice L` into `shiftedLattice (L + l)`. -/
theorem sub_halfVec_mem_shiftedLattice {L l : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ shiftedLattice L) : x - halfVec l ∈ shiftedLattice (L + l) := by
  obtain ⟨m, rfl⟩ := mem_shiftedLattice_iff_halfVec.mp hx
  exact mem_shiftedLattice_iff_halfVec.mpr ⟨m - l, by ext i; simp [intToReal_apply]; ring⟩

/-- Half-integer `1/2`-neighborhood `{k ∈ (1/2)ℤ^d : dist(k, Λ) ≤ 1/2}` of a finite `Λ ⊂ ℤ^d`. -/
@[expose] def halfIntNeighborhood (Λ : Finset (Fin d → ℤ)) : Finset (Fin d → ℝ) :=
  (Λ.biUnion fun n ↦ Fintype.piFinset fun i : Fin d ↦
    Finset.Icc (2 * n i - 1) (2 * n i + 1)).image halfVec

theorem halfIntNeighborhood_def (Λ : Finset (Fin d → ℤ)) :
    halfIntNeighborhood Λ =
      (Λ.biUnion fun n ↦ Fintype.piFinset fun i : Fin d ↦
        Finset.Icc (2 * n i - 1) (2 * n i + 1)).image halfVec := rfl

@[simp] theorem mem_halfIntNeighborhood {Λ : Finset (Fin d → ℤ)} {k : Fin d → ℝ} :
    k ∈ halfIntNeighborhood Λ ↔
      (∃ m : Fin d → ℤ, k = halfVec m) ∧ ∃ n ∈ Λ, ‖k - intToReal n‖ ≤ 1 / 2 := by
  simp only [halfIntNeighborhood, Finset.mem_image, Finset.mem_biUnion, Fintype.mem_piFinset,
    Finset.mem_Icc]
  refine ⟨fun ⟨m, ⟨n, hn, hm⟩, h⟩ ↦ h ▸ ⟨⟨m, rfl⟩, n, hn,
    pi_norm_le_iff_of_nonneg (by norm_num) |>.mpr fun i ↦ by
      rw [Pi.sub_apply, halfVec_apply, intToReal_apply, Real.norm_eq_abs, abs_le]
      have h1 : (2 * n i - 1 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast (hm i).1
      have h2 : (m i : ℝ) ≤ (2 * n i + 1 : ℝ) := by exact_mod_cast (hm i).2
      constructor <;> linarith⟩,
    fun ⟨⟨m, h⟩, n, hn, hdist⟩ ↦ ⟨m, ⟨n, hn, fun i ↦ ?_⟩, h.symm⟩⟩
  have hi : |(m i : ℝ) / 2 - (n i : ℝ)| ≤ 1 / 2 := by
    simpa [h, Real.norm_eq_abs, intToReal_apply] using
      (norm_le_pi_norm (k - intToReal n) i).trans hdist
  have h1 : (-1 : ℤ) ≤ m i - 2 * n i := by
    exact_mod_cast (by linarith [(abs_le.mp hi).1] : (-1 : ℝ) ≤ (m i : ℝ) - 2 * (n i : ℝ))
  have h2 : m i - 2 * n i ≤ (1 : ℤ) := by
    exact_mod_cast (by linarith [(abs_le.mp hi).2] : (m i : ℝ) - 2 * (n i : ℝ) ≤ 1)
  omega

/-- Preimage integer block `{n ∈ ℤ^d | intToReal n - k ∈ B}` of a finite template `B ⊂ ℝ^d`. -/
@[expose] def intBlockOfTemplate (B : Finset (Fin d → ℝ)) (k : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  (B.image fun x i ↦ ⌊x i + k i⌋).filter fun n ↦ intToReal n - k ∈ B

theorem intBlockOfTemplate_def (B : Finset (Fin d → ℝ)) (k : Fin d → ℝ) :
    intBlockOfTemplate B k =
      (B.image fun x i ↦ ⌊x i + k i⌋).filter fun n ↦ intToReal n - k ∈ B := rfl

@[simp, grind =] theorem mem_intBlockOfTemplate {B : Finset (Fin d → ℝ)} {k : Fin d → ℝ}
    {n : Fin d → ℤ} : n ∈ intBlockOfTemplate B k ↔ intToReal n - k ∈ B := by
  simp only [intBlockOfTemplate, Finset.mem_filter]
  refine ⟨And.right, fun h ↦ ⟨Finset.mem_image.mpr ⟨intToReal n - k, h, ?_⟩, h⟩⟩
  ext i; simp [intToReal_apply]

/-- Monotonicity of `intBlockOfTemplate` in the template `B`. -/
theorem intBlockOfTemplate_mono {B₁ B₂ : Finset (Fin d → ℝ)} (h : B₁ ⊆ B₂) (k : Fin d → ℝ) :
    intBlockOfTemplate B₁ k ⊆ intBlockOfTemplate B₂ k := fun _ hn ↦
  mem_intBlockOfTemplate.mpr (h (mem_intBlockOfTemplate.mp hn))

/-- Set difference commutes with `intBlockOfTemplate`. -/
theorem intBlockOfTemplate_sdiff (B A : Finset (Fin d → ℝ)) (k : Fin d → ℝ) :
    intBlockOfTemplate B k \ intBlockOfTemplate A k = intBlockOfTemplate (B \ A) k := by ext; simp

/-- Image of `intBlockOfTemplate B k` under `shiftToReal k` recovers `B` on `shiftedLattice L`. -/
theorem image_shiftToReal_intBlockOfTemplate {L : Fin d → ℤ} {B : Finset (Fin d → ℝ)}
    {k : Fin d → ℝ} (hB : (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L) (hk : k ∈ shiftedLattice L) :
    (intBlockOfTemplate B k).image (shiftToReal k) = B := by
  ext x; simp only [Finset.mem_image, mem_intBlockOfTemplate]
  refine ⟨fun ⟨n, hn, h⟩ ↦ h ▸ by rwa [shiftToReal_def, ← intToReal_def], fun hx ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_intToReal_eq_add_of_mem_shiftedLattice (hB hx) hk
  exact ⟨n, (show intToReal n - k = x by rw [hn]; abel).symm ▸ hx,
    by rw [shiftToReal_def, ← intToReal_def, hn]; abel⟩

/-- Cardinality of `intBlockOfTemplate B k` equals `B.card` when `B` and `k` lie in
`shiftedLattice L`. -/
theorem card_intBlockOfTemplate {L : Fin d → ℤ} {B : Finset (Fin d → ℝ)} {k : Fin d → ℝ}
    (hB : (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L) (hk : k ∈ shiftedLattice L) :
    (intBlockOfTemplate B k).card = B.card := by
  rw [← Finset.card_image_of_injective _ (shiftToReal_injective k),
    image_shiftToReal_intBlockOfTemplate hB hk]

/-- Diameter of `intBlockOfTemplate B k` equals `Metric.diam B` when `B` and `k` lie in
`shiftedLattice L`. -/
theorem diam_intBlockOfTemplate {L : Fin d → ℤ} {B : Finset (Fin d → ℝ)} {k : Fin d → ℝ}
    (hB : (B : Set (Fin d → ℝ)) ⊆ shiftedLattice L) (hk : k ∈ shiftedLattice L) :
    Metric.diam (intBlockOfTemplate B k : Set (Fin d → ℤ)) =
      Metric.diam (B : Set (Fin d → ℝ)) := by
  have hiso : Isometry (shiftToReal k) := Isometry.of_dist_eq fun m n ↦ by
    simp only [dist_eq_norm, shiftToReal_def, ← intToReal_def]
    rw [show (intToReal m - k) - (intToReal n - k) = intToReal m - intToReal n by abel]
    exact norm_intToReal_sub m n
  rw [← show shiftToReal k '' (intBlockOfTemplate B k : Set (Fin d → ℤ)) = B by
    rw [← Finset.coe_image, image_shiftToReal_intBlockOfTemplate hB hk], hiso.diam_image]

/-- Infinite multiscale data hierarchy across all scales `s : ℕ`, where `θ_seq`, `l_seq`, and the
centered templates `B_tpl`, `Btilde_tpl`, `A_tpl` are phase-independent while `P_set θ s` tracks
active centers at phase `θ`. -/
structure ScaleHierarchy (d : ℕ) where
  /-- Spectral root sequence `θ_s(E)` across scales `s : ℕ`. -/
  θ_seq : ℕ → ℂ
  /-- Integer resonance-difference shifts `l_i ∈ ℤ^d`. -/
  l_seq : ℕ → (Fin d → ℤ)
  /-- Centered inner resonant block templates `Ω_k^s - k`. -/
  B_tpl : ℕ → Finset (Fin d → ℝ)
  /-- Centered enlarged resonant block templates `Ω̃_k^s - k`. -/
  Btilde_tpl : ℕ → Finset (Fin d → ℝ)
  /-- Centered singular core templates `A_k^s - k`. -/
  A_tpl : ℕ → Finset (Fin d → ℝ)
  /-- Phase-dependent index sets `P_s(θ) ⊆ ℤ^d + (1/2) ∑_{i<s} l_i`. -/
  P_set : ℝ → ℕ → Set (Fin d → ℝ)
  /-- Initial inner template `{0}` at scale `0`. -/
  B_tpl_zero : B_tpl 0 = {0}
  /-- Initial enlarged template `{0}` at scale `0`. -/
  Btilde_tpl_zero : Btilde_tpl 0 = {0}
  /-- Initial core template `{0}` at scale `0`. -/
  A_tpl_zero : A_tpl 0 = {0}
  /-- Initial index set `shiftedLattice 0` at scale `0`. -/
  P_set_zero : ∀ θ : ℝ, P_set θ 0 = shiftedLattice 0

@[simp] theorem ScaleHierarchy.B_tpl_zero_eq (H : ScaleHierarchy d) : H.B_tpl 0 = {0} :=
  H.B_tpl_zero
@[simp] theorem ScaleHierarchy.Btilde_tpl_zero_eq (H : ScaleHierarchy d) : H.Btilde_tpl 0 = {0} :=
  H.Btilde_tpl_zero
@[simp] theorem ScaleHierarchy.A_tpl_zero_eq (H : ScaleHierarchy d) : H.A_tpl 0 = {0} :=
  H.A_tpl_zero
@[simp] theorem ScaleHierarchy.P_set_zero_eq (H : ScaleHierarchy d) (θ : ℝ) :
    H.P_set θ 0 = shiftedLattice 0 := H.P_set_zero θ

/-- Trivial initial `ScaleHierarchy` seeded with `θ_seq 0 = θ₀`. -/
@[expose] def ScaleHierarchy.base (θ₀ : ℂ) : ScaleHierarchy d where
  θ_seq := fun _ ↦ θ₀; l_seq := fun _ ↦ 0; B_tpl := fun _ ↦ {0}; Btilde_tpl := fun _ ↦ {0}
  A_tpl := fun _ ↦ {0}; P_set := fun _ s ↦ if s = 0 then shiftedLattice 0 else ∅
  B_tpl_zero := rfl; Btilde_tpl_zero := rfl; A_tpl_zero := rfl; P_set_zero := fun _ ↦ by simp

@[simp] theorem ScaleHierarchy.base_θ_seq (θ₀ : ℂ) (s : ℕ) :
    (ScaleHierarchy.base (d := d) θ₀).θ_seq s = θ₀ := rfl

@[simp] theorem ScaleHierarchy.base_l_seq (θ₀ : ℂ) (i : ℕ) :
    (ScaleHierarchy.base (d := d) θ₀).l_seq i = 0 := rfl

/-- Update a `ScaleHierarchy` at scale `s + 1` (and shift `l_seq s := l_cur`), leaving all data at
scales `≤ s` and shifts `< s` unchanged. -/
@[expose] def ScaleHierarchy.updateAt (H : ScaleHierarchy d) (s : ℕ) (θ_next : ℂ)
    (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) : ScaleHierarchy d where
  θ_seq t := if t = s + 1 then θ_next else H.θ_seq t
  l_seq i := if i = s then l_cur else H.l_seq i
  B_tpl t := if t = s + 1 then B_next else H.B_tpl t
  Btilde_tpl t := if t = s + 1 then Btilde_next else H.Btilde_tpl t
  A_tpl t := if t = s + 1 then A_next else H.A_tpl t
  P_set θ t := if t = s + 1 then P_next θ else H.P_set θ t
  B_tpl_zero := by simp [H.B_tpl_zero]
  Btilde_tpl_zero := by simp [H.Btilde_tpl_zero]
  A_tpl_zero := by simp [H.A_tpl_zero]
  P_set_zero θ := by simp [H.P_set_zero θ]

@[simp] theorem ScaleHierarchy.updateAt_θ_seq_self (H : ScaleHierarchy d) (s : ℕ) (θ_next : ℂ)
    (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) :
    (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next).θ_seq (s + 1) = θ_next := by
  simp [ScaleHierarchy.updateAt]

@[simp] theorem ScaleHierarchy.updateAt_l_seq_self (H : ScaleHierarchy d) (s : ℕ) (θ_next : ℂ)
    (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) :
    (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next).l_seq s = l_cur := by
  simp [ScaleHierarchy.updateAt]

@[simp] theorem ScaleHierarchy.updateAt_B_tpl_self (H : ScaleHierarchy d) (s : ℕ) (θ_next : ℂ)
    (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) :
    (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next).B_tpl (s + 1) = B_next := by
  simp [ScaleHierarchy.updateAt]

@[simp] theorem ScaleHierarchy.updateAt_Btilde_tpl_self (H : ScaleHierarchy d) (s : ℕ)
    (θ_next : ℂ) (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) :
    (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next).Btilde_tpl (s + 1) =
      Btilde_next := by
  simp [ScaleHierarchy.updateAt]

@[simp] theorem ScaleHierarchy.updateAt_A_tpl_self (H : ScaleHierarchy d) (s : ℕ) (θ_next : ℂ)
    (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) :
    (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next).A_tpl (s + 1) = A_next := by
  simp [ScaleHierarchy.updateAt]

@[simp] theorem ScaleHierarchy.updateAt_P_set_self (H : ScaleHierarchy d) (s : ℕ) (θ_next : ℂ)
    (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) (θ : ℝ) :
    (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next).P_set θ (s + 1) = P_next θ := by
  simp [ScaleHierarchy.updateAt]

/-- Resonant integer block `Ω_k^s = {n ∈ ℤ^d : n - k ∈ B_tpl s}`. -/
@[expose] def omegaBlock (H : ScaleHierarchy d) (s : ℕ) (k : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  intBlockOfTemplate (H.B_tpl s) k

theorem omegaBlock_def (H : ScaleHierarchy d) (s : ℕ) (k : Fin d → ℝ) :
    omegaBlock H s k = intBlockOfTemplate (H.B_tpl s) k := rfl

/-- Enlarged resonant integer block `Ω̃_k^s` from `Btilde_tpl s`. -/
@[expose] def omegaTildeBlock (H : ScaleHierarchy d) (s : ℕ) (k : Fin d → ℝ) :
    Finset (Fin d → ℤ) := intBlockOfTemplate (H.Btilde_tpl s) k

theorem omegaTildeBlock_def (H : ScaleHierarchy d) (s : ℕ) (k : Fin d → ℝ) :
    omegaTildeBlock H s k = intBlockOfTemplate (H.Btilde_tpl s) k := rfl

/-- Core singular integer subset `A_k^s = {n ∈ ℤ^d : n - k ∈ A_tpl s}`. -/
@[expose] def coreBlock (H : ScaleHierarchy d) (s : ℕ) (k : Fin d → ℝ) : Finset (Fin d → ℤ) :=
  intBlockOfTemplate (H.A_tpl s) k

theorem coreBlock_def (H : ScaleHierarchy d) (s : ℕ) (k : Fin d → ℝ) :
    coreBlock H s k = intBlockOfTemplate (H.A_tpl s) k := rfl

@[simp, grind =] theorem mem_omegaBlock {H : ScaleHierarchy d} {s : ℕ} {k : Fin d → ℝ}
    {n : Fin d → ℤ} : n ∈ omegaBlock H s k ↔ intToReal n - k ∈ H.B_tpl s := mem_intBlockOfTemplate
@[simp, grind =] theorem mem_omegaTildeBlock {H : ScaleHierarchy d} {s : ℕ} {k : Fin d → ℝ}
    {n : Fin d → ℤ} : n ∈ omegaTildeBlock H s k ↔ intToReal n - k ∈ H.Btilde_tpl s :=
  mem_intBlockOfTemplate
@[simp, grind =] theorem mem_coreBlock {H : ScaleHierarchy d} {s : ℕ} {k : Fin d → ℝ}
    {n : Fin d → ℤ} : n ∈ coreBlock H s k ↔ intToReal n - k ∈ H.A_tpl s := mem_intBlockOfTemplate
@[simp] theorem omegaBlock_zero_intToReal (H : ScaleHierarchy d) (m : Fin d → ℤ) :
    omegaBlock H 0 (intToReal m) = {m} := by ext n; simp [sub_eq_zero, intToReal_injective.eq_iff]
@[simp] theorem omegaTildeBlock_zero_intToReal (H : ScaleHierarchy d) (m : Fin d → ℤ) :
    omegaTildeBlock H 0 (intToReal m) = {m} := by
  ext n; simp [sub_eq_zero, intToReal_injective.eq_iff]
@[simp] theorem coreBlock_zero_intToReal (H : ScaleHierarchy d) (m : Fin d → ℤ) :
    coreBlock H 0 (intToReal m) = {m} := by ext n; simp [sub_eq_zero, intToReal_injective.eq_iff]

/-- Inner-block diameter `ζ_s = \mathrm{diam}(B_tpl s)`. -/
@[expose] def zetaSeq (H : ScaleHierarchy d) (s : ℕ) : ℝ :=
  Metric.diam (H.B_tpl s : Set (Fin d → ℝ))

theorem zetaSeq_def (H : ScaleHierarchy d) (s : ℕ) :
    zetaSeq H s = Metric.diam (H.B_tpl s : Set (Fin d → ℝ)) := rfl

/-- Enlarged-block diameter `ζ̃_s = \mathrm{diam}(Btilde_tpl s)`. -/
@[expose] def zetaTildeSeq (H : ScaleHierarchy d) (s : ℕ) : ℝ :=
  Metric.diam (H.Btilde_tpl s : Set (Fin d → ℝ))

theorem zetaTildeSeq_def (H : ScaleHierarchy d) (s : ℕ) :
    zetaTildeSeq H s = Metric.diam (H.Btilde_tpl s : Set (Fin d → ℝ)) := rfl

/-- Nonnegativity of `zetaSeq H s`. -/
theorem zetaSeq_nonneg (H : ScaleHierarchy d) (s : ℕ) : 0 ≤ zetaSeq H s := Metric.diam_nonneg

/-- Nonnegativity of `zetaTildeSeq H s`. -/
theorem zetaTildeSeq_nonneg (H : ScaleHierarchy d) (s : ℕ) : 0 ≤ zetaTildeSeq H s :=
  Metric.diam_nonneg

/-- Diameter of `omegaBlock H s k` equals `zetaSeq H s` on the shifted lattice. -/
theorem diam_omegaBlock_eq_zetaSeq {H : ScaleHierarchy d} {s : ℕ} {k : Fin d → ℝ}
    (hB : (H.B_tpl s : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H.l_seq s))
    (hk : k ∈ shiftedLattice (cumShift H.l_seq s)) :
    Metric.diam (omegaBlock H s k : Set (Fin d → ℤ)) = zetaSeq H s := diam_intBlockOfTemplate hB hk

/-- Diameter of `omegaTildeBlock H s k` equals `zetaTildeSeq H s` on the shifted lattice. -/
theorem diam_omegaTildeBlock_eq_zetaTildeSeq {H : ScaleHierarchy d} {s : ℕ} {k : Fin d → ℝ}
    (hB : (H.Btilde_tpl s : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H.l_seq s))
    (hk : k ∈ shiftedLattice (cumShift H.l_seq s)) :
    Metric.diam (omegaTildeBlock H s k : Set (Fin d → ℤ)) = zetaTildeSeq H s :=
  diam_intBlockOfTemplate hB hk

/-- Positive-branch resonant set `Q_s^+(θ)` with threshold `δ_s`. -/
@[expose] def QPlus (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Set (Fin d → ℝ) :=
  {k ∈ H.P_set θ s | torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s) <
    deltaSeq γ ε₀ s}

theorem mem_QPlus {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ} {θ : ℝ} {s : ℕ}
    {k : Fin d → ℝ} :
    k ∈ QPlus H ω γ ε₀ θ s ↔
      k ∈ H.P_set θ s ∧
        torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s) < deltaSeq γ ε₀ s :=
  Iff.rfl

/-- Negative-branch resonant set `Q_s^-(θ)` with threshold `δ_s`. -/
@[expose] def QMinus (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Set (Fin d → ℝ) :=
  {k ∈ H.P_set θ s | torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) <
    deltaSeq γ ε₀ s}

theorem mem_QMinus {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ} {θ : ℝ} {s : ℕ}
    {k : Fin d → ℝ} :
    k ∈ QMinus H ω γ ε₀ θ s ↔
      k ∈ H.P_set θ s ∧
        torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) < deltaSeq γ ε₀ s :=
  Iff.rfl

/-- Full resonant set `Q_s(θ) = Q_s^+(θ) ∪ Q_s^-(θ)`. -/
@[expose] def QSet (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Set (Fin d → ℝ) := QPlus H ω γ ε₀ θ s ∪ QMinus H ω γ ε₀ θ s

theorem qSet_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    QSet H ω γ ε₀ θ s = QPlus H ω γ ε₀ θ s ∪ QMinus H ω γ ε₀ θ s := rfl

/-- Enlarged positive-branch resonant set `Q̃_s^+(θ)` at threshold `δ_s^(2/3)`. -/
@[expose] def QtildePlus (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Set (Fin d → ℝ) :=
  {k ∈ H.P_set θ s | torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s) <
    (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)}

theorem mem_QtildePlus {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ} {θ : ℝ} {s : ℕ}
    {k : Fin d → ℝ} :
    k ∈ QtildePlus H ω γ ε₀ θ s ↔
      k ∈ H.P_set θ s ∧
        torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s) <
          (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) :=
  Iff.rfl

/-- Enlarged negative-branch resonant set `Q̃_s^-(θ)` at threshold `δ_s^(2/3)`. -/
@[expose] def QtildeMinus (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Set (Fin d → ℝ) :=
  {k ∈ H.P_set θ s | torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) <
    (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3)}

theorem mem_QtildeMinus {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ} {θ : ℝ} {s : ℕ}
    {k : Fin d → ℝ} :
    k ∈ QtildeMinus H ω γ ε₀ θ s ↔
      k ∈ H.P_set θ s ∧
        torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) <
          (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) :=
  Iff.rfl

/-- Full enlarged resonant set `Q̃_s(θ) = Q̃_s^+(θ) ∪ Q̃_s^-(θ)`. -/
@[expose] def QtildeSet (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Set (Fin d → ℝ) := QtildePlus H ω γ ε₀ θ s ∪ QtildeMinus H ω γ ε₀ θ s

theorem qtildeSet_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    QtildeSet H ω γ ε₀ θ s = QtildePlus H ω γ ε₀ θ s ∪ QtildeMinus H ω γ ε₀ θ s := rfl

/-- Proximity regime `dist(Q̃_s^-, Q_s^+) ≤ 100 N_{s+1}^3` at phase `θ` and scale `s`. -/
@[expose] def IsCaseC2At (H : ScaleHierarchy d) (ω : Fin d → ℝ) (τ γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Prop :=
  ∃ i ∈ QPlus H ω γ ε₀ θ s, ∃ j ∈ QtildeMinus H ω γ ε₀ θ s,
    ‖i - j‖ ≤ 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3

theorem isCaseC2At_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (τ γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    IsCaseC2At H ω τ γ ε₀ θ s ↔
      ∃ i ∈ QPlus H ω γ ε₀ θ s, ∃ j ∈ QtildeMinus H ω γ ε₀ θ s,
        ‖i - j‖ ≤ 100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 := Iff.rfl

/-- Separated regime `dist(Q̃_s^-, Q_s^+) > 100 N_{s+1}^3` at phase `θ` and scale `s`. -/
@[expose] def IsCaseC1At (H : ScaleHierarchy d) (ω : Fin d → ℝ) (τ γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    Prop :=
  ∀ i ∈ QPlus H ω γ ε₀ θ s, ∀ j ∈ QtildeMinus H ω γ ε₀ θ s,
    100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 < ‖i - j‖

theorem isCaseC1At_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (τ γ ε₀ : ℝ) (θ : ℝ) (s : ℕ) :
    IsCaseC1At H ω τ γ ε₀ θ s ↔
      ∀ i ∈ QPlus H ω γ ε₀ θ s, ∀ j ∈ QtildeMinus H ω γ ε₀ θ s,
        100 * (scaleN τ γ ε₀ (s + 1) : ℝ) ^ 3 < ‖i - j‖ := Iff.rfl

/-- Logical negation of `IsCaseC2At` is `IsCaseC1At`. -/
theorem not_isCaseC2At_iff_isCaseC1At (H : ScaleHierarchy d) (ω : Fin d → ℝ) (τ γ ε₀ : ℝ)
    (θ : ℝ) (s : ℕ) : ¬ IsCaseC2At H ω τ γ ε₀ θ s ↔ IsCaseC1At H ω τ γ ε₀ θ s := by
  simp only [IsCaseC2At, IsCaseC1At, not_exists, not_and, not_le]

/-- Multiscale `s`-goodness of a finite subset `Λ ⊂ ℤ^d` at phase `θ`; at `s = 0` this reduces to
disjointness from `Q_0(θ)`. -/
@[expose] def IsGoodAtScale (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) (θ : ℝ)
    (Λ : Finset (Fin d → ℤ)) : Prop :=
  (∀ s' < s, ∀ k' ∈ QSet H ω γ ε₀ θ s', ∀ k ∈ H.P_set θ (s' + 1),
    omegaTildeBlock H s' k' ⊆ Λ → omegaTildeBlock H s' k' ⊆ omegaBlock H (s' + 1) k →
    omegaTildeBlock H (s' + 1) k ⊆ Λ) ∧
  ∀ k ∈ H.P_set θ s, omegaTildeBlock H s k ⊆ Λ → k ∉ QSet H ω γ ε₀ θ s

theorem isGoodAtScale_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) (θ : ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    IsGoodAtScale H ω γ ε₀ s θ Λ ↔
      (∀ s' < s, ∀ k' ∈ QSet H ω γ ε₀ θ s', ∀ k ∈ H.P_set θ (s' + 1),
        omegaTildeBlock H s' k' ⊆ Λ → omegaTildeBlock H s' k' ⊆ omegaBlock H (s' + 1) k →
        omegaTildeBlock H (s' + 1) k ⊆ Λ) ∧
      ∀ k ∈ H.P_set θ s, omegaTildeBlock H s k ⊆ Λ → k ∉ QSet H ω γ ε₀ θ s := Iff.rfl

/-- At scale `0`, `IsGoodAtScale` is equivalent to disjointness of `Λ` from `Q_0(θ)`. -/
theorem isGoodAtScale_zero_iff (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ)
    (Λ : Finset (Fin d → ℤ)) :
    IsGoodAtScale H ω γ ε₀ 0 θ Λ ↔
      ((Λ.image intToReal : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ∩ QSet H ω γ ε₀ θ 0 = ∅ := by
  simp only [IsGoodAtScale, Nat.not_lt_zero, false_implies, implies_true, true_and, H.P_set_zero_eq,
    Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image]
  refine ⟨fun h _ ⟨⟨m, hm, hx⟩, hq⟩ ↦
    h (intToReal m) (intToReal_mem_shiftedLattice_zero m) (by simp [hm]) (hx.symm ▸ hq),
    fun h k hk hsub hq ↦ ?_⟩
  obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp hk
  have hkm : k = intToReal m := by ext i; simp [hm]
  subst hkm; rw [omegaTildeBlock_zero_intToReal, Finset.singleton_subset_iff] at hsub
  exact h (intToReal m) ⟨⟨m, hsub, rfl⟩, hq⟩

/-- Equivalence between `IsGoodAtScale` at scale `0` and `zeroGoodSet`. -/
theorem isGoodAtScale_zero_iff_zeroGoodSet (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ)
    (θ : ℝ) (Λ : Finset (Fin d → ℤ)) :
    IsGoodAtScale H ω γ ε₀ 0 θ Λ ↔
      zeroGoodSet ω (θ : ℂ) (H.θ_seq 0) (deltaSeq γ ε₀ 0) (Λ : Set (Fin d → ℤ)) := by
  rw [zeroGoodSet_def]
  simp only [IsGoodAtScale, Nat.not_lt_zero, false_implies, implies_true, true_and, H.P_set_zero_eq,
    Finset.mem_coe, le_min_iff]
  refine ⟨fun h m hm ↦ ?_, fun h k hk hsub hq ↦ ?_⟩
  · have hnot := h (intToReal m) (intToReal_mem_shiftedLattice_zero m) (by simp [hm])
    simp only [QSet, QPlus, QMinus, Set.mem_union, Set.mem_ofPred_eq, H.P_set_zero_eq,
      intToReal_mem_shiftedLattice_zero, true_and, not_or, not_lt] at hnot
    rwa [intToReal_def, realDotOmega_intCast, Complex.ofReal_add] at hnot
  · obtain ⟨m, hm⟩ := mem_shiftedLattice_iff_halfVec.mp hk
    have hkm : k = intToReal m := by ext i; simp [hm]
    subst hkm; rw [omegaTildeBlock_zero_intToReal, Finset.singleton_subset_iff] at hsub
    rcases hq with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;>
      simp only [intToReal_def, realDotOmega_intCast, Complex.ofReal_add] at hq' <;>
      linarith [(h m hsub).1, (h m hsub).2]

/-- Supremum over `{k ∈ P_s(θ) : Ω̃_k^s ⊆ Λ}` of
`‖θ + k·ω - θ_s‖_𝕋⁻¹ * ‖θ + k·ω + θ_s‖_𝕋⁻¹`. -/
@[expose] def goodResonantSup (H : ScaleHierarchy d) (ω : Fin d → ℝ) (θ : ℝ) (s : ℕ)
    (Λ : Finset (Fin d → ℤ)) : ℝ :=
  sSup ((fun k ↦ (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
      (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))⁻¹) ''
    {k ∈ H.P_set θ s | omegaTildeBlock H s k ⊆ Λ})

theorem goodResonantSup_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (θ : ℝ) (s : ℕ)
    (Λ : Finset (Fin d → ℤ)) :
    goodResonantSup H ω θ s Λ =
      sSup ((fun k ↦ (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
          (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))⁻¹) ''
        {k ∈ H.P_set θ s | omegaTildeBlock H s k ⊆ Λ}) := rfl

/-- Nonnegativity of `goodResonantSup`. -/
theorem goodResonantSup_nonneg (H : ScaleHierarchy d) (ω : Fin d → ℝ) (θ : ℝ) (s : ℕ)
    (Λ : Finset (Fin d → ℤ)) : 0 ≤ goodResonantSup H ω θ s Λ :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ mul_nonneg
    (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (inv_nonneg.mpr (torusComplexNorm_nonneg _))

/-- Upper bound for `goodResonantSup` from a uniform bound on each `k ∈ P_s(θ)` with
`Ω̃_k^s ⊆ Λ`. -/
theorem goodResonantSup_le {H : ScaleHierarchy d} {ω : Fin d → ℝ} {θ : ℝ} {s : ℕ}
    {Λ : Finset (Fin d → ℤ)} {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ k ∈ H.P_set θ s, omegaTildeBlock H s k ⊆ Λ →
      (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))⁻¹ ≤ M) :
    goodResonantSup H ω θ s Λ ≤ M := by
  dsimp only [goodResonantSup]
  by_cases hS : ((fun k ↦ (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
    (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))⁻¹) ''
    {k ∈ H.P_set θ s | omegaTildeBlock H s k ⊆ Λ}).Nonempty
  · exact csSup_le hS fun _ ⟨k, ⟨hkP, hkΛ⟩, hx⟩ ↦ hx ▸ h k hkP hkΛ
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]; exact hM

/-- When `Λ` contains no enlarged block `Ω̃_k^s` (`k ∈ P_s(θ)`), `goodResonantSup` vanishes. -/
theorem goodResonantSup_eq_zero_of_empty {H : ScaleHierarchy d} {ω : Fin d → ℝ} {θ : ℝ} {s : ℕ}
    {Λ : Finset (Fin d → ℤ)} (h : ∀ k ∈ H.P_set θ s, ¬ omegaTildeBlock H s k ⊆ Λ) :
    goodResonantSup H ω θ s Λ = 0 := by
  rw [goodResonantSup, show {k ∈ H.P_set θ s | omegaTildeBlock H s k ⊆ Λ} = ∅ from
    Set.eq_empty_iff_forall_notMem.mpr fun k ⟨hk, hsub⟩ ↦ h k hk hsub,
    Set.image_empty, Real.sSup_empty]

/-- On an `s`-good set `Λ`, each `k ∈ P_s(θ)` with `Ω̃_k^s ⊆ Λ` is bounded by `goodResonantSup`. -/
theorem le_goodResonantSup_of_isGoodAtScale {H : ScaleHierarchy d} {ω : Fin d → ℝ} {γ ε₀ : ℝ}
    {s : ℕ} {θ : ℝ} {Λ : Finset (Fin d → ℤ)} (hgood : IsGoodAtScale H ω γ ε₀ s θ Λ)
    (hδ : 0 < deltaSeq γ ε₀ s) {k : Fin d → ℝ} (hk : k ∈ H.P_set θ s)
    (hsub : omegaTildeBlock H s k ⊆ Λ) :
    (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
      (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))⁻¹ ≤
      goodResonantSup H ω θ s Λ := by
  refine le_csSup ⟨(deltaSeq γ ε₀ s)⁻¹ * (deltaSeq γ ε₀ s)⁻¹, ?_⟩ ⟨k, ⟨hk, hsub⟩, rfl⟩
  rintro _ ⟨j, ⟨hjP, hjΛ⟩, rfl⟩
  have hnot := hgood.2 j hjP hjΛ
  simp only [QSet, QPlus, QMinus, Set.mem_union, Set.mem_ofPred_eq, hjP, true_and, not_or,
    not_lt] at hnot
  exact mul_le_mul (inv_anti₀ hδ hnot.2) (inv_anti₀ hδ hnot.1)
    (inv_nonneg.mpr (torusComplexNorm_nonneg _)) (inv_nonneg.mpr hδ.le)

/-- Centered template Schur complement `S_s(z)` on `H.A_tpl s` inside `H.Btilde_tpl s`. -/
@[expose] def templateSchurMat (H : ScaleHierarchy d) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε E : ℂ) (s : ℕ) (z : ℂ) : Matrix ↥(H.A_tpl s) ↥(H.A_tpl s) ℂ :=
  schurComplement (blockOpMat ((H.Btilde_tpl s \ H.A_tpl s) ∪ H.A_tpl s)
    v ω E ε (liftHopping φ) z)

theorem templateSchurMat_def (H : ScaleHierarchy d) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε E : ℂ) (s : ℕ) (z : ℂ) :
    templateSchurMat H v ω φ ε E s z =
      schurComplement (blockOpMat ((H.Btilde_tpl s \ H.A_tpl s) ∪ H.A_tpl s)
        v ω E ε (liftHopping φ) z) := rfl

/-- Geometric block-hierarchy invariant `(a)_s` (with inner-box radius `100 N_s^3` in the
proximity regime, nestedness across lower scales, pairwise separation, and origin symmetry). -/
structure ScalePropA (H : ScaleHierarchy d) (ω : Fin d → ℝ) (τ γ ε₀ : ℝ) (s : ℕ) : Prop where
  /-- Index sets `P_s(θ)` lie inside the shifted lattice. -/
  P_sub : ∀ θ : ℝ, H.P_set θ s ⊆ shiftedLattice (cumShift H.l_seq s)
  /-- Inner template `B_tpl s` lies inside the shifted lattice. -/
  B_sub : (H.B_tpl s : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H.l_seq s)
  /-- Enlarged template `Btilde_tpl s` lies inside the shifted lattice. -/
  Btilde_sub : (H.Btilde_tpl s : Set (Fin d → ℝ)) ⊆ shiftedLattice (cumShift H.l_seq s)
  /-- Inner template is contained in the enlarged template. -/
  B_sub_Btilde : H.B_tpl s ⊆ H.Btilde_tpl s
  /-- Inner template is origin-symmetric. -/
  B_symm : ∀ x, x ∈ H.B_tpl s ↔ -x ∈ H.B_tpl s
  /-- Enlarged template is origin-symmetric. -/
  Btilde_symm : ∀ x, x ∈ H.Btilde_tpl s ↔ -x ∈ H.Btilde_tpl s
  /-- Separated-regime `(C1)_{s-1}` shift, center set, and inner/outer box bounds. -/
  caseC1 : IsCaseC1At H ω τ γ ε₀ 0 (s - 1) →
    H.l_seq (s - 1) = 0 ∧ (∀ θ : ℝ, H.P_set θ s = QSet H ω γ ε₀ θ (s - 1)) ∧
    (∀ x ∈ shiftedLattice (cumShift H.l_seq s), ‖x‖ ≤ (scaleN τ γ ε₀ s : ℝ) → x ∈ H.B_tpl s) ∧
    (∀ x ∈ H.B_tpl s, ‖x‖ ≤ (scaleN τ γ ε₀ s : ℝ) + 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5) ∧
    (∀ x ∈ shiftedLattice (cumShift H.l_seq s),
      ‖x‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 3 → x ∈ H.Btilde_tpl s) ∧
    (∀ x ∈ H.Btilde_tpl s,
      ‖x‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 3 + 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5)
  /-- Proximity-regime `(C2)_{s-1}` shift, center set, half-integer center, and box bounds. -/
  caseC2 : IsCaseC2At H ω τ γ ε₀ 0 (s - 1) →
    ‖H.l_seq (s - 1)‖ ≤ 100 * (scaleN τ γ ε₀ s : ℝ) ^ 3 ∧
    (∀ θ : ℝ, ∃ i ∈ QPlus H ω γ ε₀ θ (s - 1), ∃ j ∈ QtildeMinus H ω γ ε₀ θ (s - 1),
      intToReal (H.l_seq (s - 1)) = i - j) ∧
    (∀ θ : ℝ, H.P_set θ s = {k | k - halfVec (H.l_seq (s - 1)) ∈ QMinus H ω γ ε₀ θ (s - 1) ∨
      k + halfVec (H.l_seq (s - 1)) ∈ QPlus H ω γ ε₀ θ (s - 1)}) ∧
    (∃ c : ℝ, (c = 0 ∨ c = 1 / 2) ∧
      torusComplexNorm ((realDotOmega (halfVec (H.l_seq (s - 1))) ω : ℂ) +
        H.θ_seq (s - 1) - (c : ℂ)) < (deltaSeq γ ε₀ (s - 1)) ^ ((2 : ℝ) / 3) ∧
      ∀ θ : ℝ, ∀ k ∈ H.P_set θ s,
        torusRealNorm (θ + realDotOmega k ω - c) < 3 * (deltaSeq γ ε₀ (s - 1)) ^ ((2 : ℝ) / 3)) ∧
    (∀ x ∈ shiftedLattice (cumShift H.l_seq s),
      ‖x‖ ≤ 100 * (scaleN τ γ ε₀ s : ℝ) ^ 3 → x ∈ H.B_tpl s) ∧
    (∀ x ∈ H.B_tpl s,
      ‖x‖ ≤ 100 * (scaleN τ γ ε₀ s : ℝ) ^ 3 + 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5) ∧
    (∀ x ∈ shiftedLattice (cumShift H.l_seq s),
      ‖x‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 → x ∈ H.Btilde_tpl s) ∧
    (∀ x ∈ H.Btilde_tpl s,
      ‖x‖ ≤ (scaleN τ γ ε₀ s : ℝ) ^ 5 + 50 * (scaleN τ γ ε₀ (s - 1) : ℝ) ^ 5)
  /-- Inner block nestedness against lower-scale enlarged blocks. -/
  nest_B : ∀ θ : ℝ, ∀ k ∈ H.P_set θ s, ∀ s' < s, ∀ k' ∈ H.P_set θ s',
    (omegaBlock H s k ∩ omegaTildeBlock H s' k').Nonempty →
      omegaTildeBlock H s' k' ⊆ omegaBlock H s k
  /-- Enlarged block nestedness against lower-scale enlarged blocks. -/
  nest_Btilde : ∀ θ : ℝ, ∀ k ∈ H.P_set θ s, ∀ s' < s, ∀ k' ∈ H.P_set θ s',
    (omegaTildeBlock H s k ∩ omegaTildeBlock H s' k').Nonempty →
      omegaTildeBlock H s' k' ⊆ omegaTildeBlock H s k
  /-- Pairwise separation `> 10 ζ̃_s` between distinct enlarged blocks. -/
  sep : ∀ θ : ℝ, ∀ k ∈ H.P_set θ s, ∀ k' ∈ H.P_set θ s, k ≠ k' →
    ∀ x ∈ omegaTildeBlock H s k, ∀ y ∈ omegaTildeBlock H s k', 10 * zetaTildeSeq H s < ‖x - y‖

/-- Resonance-covering invariant `(b)_s`: every `Ω̃_{k'}^{s-1}` (`k' ∈ Q_{s-1}`) lies in some
`Ω_k^s` (`k ∈ P_s`). -/
@[expose] def ScalePropB (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) : Prop :=
  ∀ θ : ℝ, ∀ k' ∈ QSet H ω γ ε₀ θ (s - 1), ∃ k ∈ H.P_set θ s,
    omegaTildeBlock H (s - 1) k' ⊆ omegaBlock H s k

theorem scalePropB_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) :
    ScalePropB H ω γ ε₀ s ↔
      ∀ θ : ℝ, ∀ k' ∈ QSet H ω γ ε₀ θ (s - 1), ∃ k ∈ H.P_set θ s,
        omegaTildeBlock H (s - 1) k' ⊆ omegaBlock H s k := Iff.rfl

/-- Singular-core invariant `(c)_s`: origin-symmetric `A_tpl s ⊆ B_tpl s` with `1 ≤ #A_tpl s ≤ 2^s`
whose complement `Ω̃_k^s \ A_k^s` is `(s - 1)`-good. -/
structure ScalePropC (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) : Prop where
  /-- Core template is contained in the inner template. -/
  A_sub_B : H.A_tpl s ⊆ H.B_tpl s
  /-- Core template is nonempty. -/
  one_le_card : 1 ≤ (H.A_tpl s).card
  /-- Core cardinality is bounded by `2^s`. -/
  card_le : (H.A_tpl s).card ≤ 2 ^ s
  /-- Core template is origin-symmetric. -/
  A_symm : ∀ x, x ∈ H.A_tpl s ↔ -x ∈ H.A_tpl s
  /-- Punctured enlarged block `Ω̃_k^s \ A_k^s` is `(s - 1)`-good. -/
  sdiff_good : ∀ θ : ℝ, ∀ k ∈ H.P_set θ s,
    IsGoodAtScale H ω γ ε₀ (s - 1) θ (omegaTildeBlock H s k \ coreBlock H s k)

/-- Schur-complement and `0`-Sobolev Green's function invariant `(d)_s` at scale `s`. -/
structure ScalePropD (H : ScaleHierarchy d) (R : ℝ) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε E : ℂ) (γ ε₀ : ℝ) (s : ℕ) : Prop where
  /-- Spectral root `θ_s` lies in the complex strip `|Im z| < R / 2`. -/
  θ_mem : H.θ_seq s ∈ complexStrip (R / 2)
  /-- Uniform diagonal-dominance bound on `templateSchurMat` when `|Im θ_{s-1}| < δ_{s-1}`. -/
  schur_dom : |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1) →
    ∃ dBound : (Fin d → ℝ) → ℝ, (∀ k, 0 ≤ dBound k) ∧
      ∑ k ∈ diffFinset (H.A_tpl s) (H.A_tpl s), dBound k <
        2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l ∧
      2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l < 4 * stripSupNorm R v ∧
      ∀ z : ℂ, min (torusComplexNorm (z + H.θ_seq s)) (torusComplexNorm (z - H.θ_seq s)) <
          (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 2) →
        ∀ k, (rectMatDiagSup (templateSchurMat H v ω φ ε E s z) k : ℝ) ≤ dBound k
  /-- Complement invertibility and Schur determinant lower bound when `|Im θ_{s-1}| < δ_{s-1}`. -/
  schur_det : |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1) →
    ∀ z : ℂ, min (torusComplexNorm (z + H.θ_seq s)) (torusComplexNorm (z - H.θ_seq s)) <
        (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 2) →
      IsUnit (blockOpMat (H.Btilde_tpl s \ H.A_tpl s) v ω E ε (liftHopping φ) z).det ∧
      (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 75) *
        torusComplexNorm (z - H.θ_seq s) * torusComplexNorm (z + H.θ_seq s) ≤
        ‖(templateSchurMat H v ω φ ε E s z).det‖
  /-- Invertibility and `0`-Sobolev Green's function bound on `Ω̃_k^s` away from `∓θ_s`. -/
  green_zero : ∀ θ : ℝ, ∀ k ∈ H.P_set θ s,
    torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s) ≠ 0 →
    torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s) ≠ 0 →
    IsInvertibleOn (omegaTildeBlock H s k : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
    sobolevNorm 0 (greenOp (omegaTildeBlock H s k : Set (Fin d → ℤ))
        (shiftedOp v ω φ ε (θ : ℂ) E)) <
      ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(1 : ℝ) / 15) *
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s))⁻¹ *
        (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))⁻¹)
  /-- Exact Schur determinant vanishing at `θ_s` when `|Im θ_{s-1}| < δ_{s-1}`. -/
  det_zero : |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1) →
    (templateSchurMat H v ω φ ε E s (H.θ_seq s)).det = 0

/-- Diagonal-dominance bound on `templateSchurMat` implies the `matZeroNorm` estimate. -/
theorem ScalePropD.matZeroNorm_templateSchurMat_lt {H : ScaleHierarchy d} {R : ℝ} {v : ℂ → ℂ}
    {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε E : ℂ} {γ ε₀ : ℝ} {s : ℕ}
    (hD : ScalePropD H R v ω φ ε E γ ε₀ s)
    (hact : |(H.θ_seq (s - 1)).im| < deltaSeq γ ε₀ (s - 1)) {z : ℂ}
    (hz : min (torusComplexNorm (z + H.θ_seq s)) (torusComplexNorm (z - H.θ_seq s)) <
      (deltaSeq γ ε₀ s) ^ ((1 : ℝ) / 2)) :
    matZeroNorm (templateSchurMat H v ω φ ε E s z) <
      2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l ∧
    2 * stripSupNorm R v + ∑ l ∈ Finset.range s, deltaSeq γ ε₀ l < 4 * stripSupNorm R v := by
  obtain ⟨dBound, _, hsum_lt, h4_lt, hdom⟩ := hD.schur_dom hact
  refine ⟨lt_of_le_of_lt ?_ hsum_lt, h4_lt⟩
  change rectMatZeroNorm (templateSchurMat H v ω φ ε E s z) ≤ _
  rw [rectMatZeroNorm_def]; exact Finset.sum_le_sum fun k _ ↦ hdom z hz k

/-- Off-diagonal Sobolev Green's function invariant `(e)_s` on `P_s \ Q_s` and on `s`-good sets
(including the `max 1` floor on `goodResonantSup`). -/
structure ScalePropE (H : ScaleHierarchy d) (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ)
    (ε E : ℂ) (γ ε₀ α₁ : ℝ) (s : ℕ) : Prop where
  /-- Non-resonant block invertibility and `α`-Sobolev bound for `k ∈ P_s \ Q_s`. -/
  nonres_block : ∀ θ : ℝ, ∀ k ∈ H.P_set θ s, k ∉ QSet H ω γ ε₀ θ s →
    IsInvertibleOn (omegaTildeBlock H s k : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (omegaTildeBlock H s k : Set (Fin d → ℤ))
          (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H s) ^ α * (deltaSeq γ ε₀ s) ^ (-(7 : ℝ) / 3))
  /-- Invertibility, `0`-Sobolev, and `α`-Sobolev Green's function bounds on every `s`-good `Λ`. -/
  good_set : ∀ θ : ℝ, ∀ Λ : Finset (Fin d → ℤ), IsGoodAtScale H ω γ ε₀ s θ Λ →
    IsInvertibleOn (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E) ∧
    sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
      ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(2 : ℝ) / 15) *
        max 1 (goodResonantSup H ω θ s Λ)) ∧
    sobolevNorm 0 (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
      ENNReal.ofReal ((deltaSeq γ ε₀ s) ^ (-(32 : ℝ) / 15)) ∧
    ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (Λ : Set (Fin d → ℤ)) (shiftedOp v ω φ ε (θ : ℂ) E)) <
        ENNReal.ofReal ((zetaSeq H s) ^ α * (deltaSeq γ ε₀ s) ^ (-(14 : ℝ) / 3))

/-- Resonant-capture invariant `(f)_s`: every shifted-lattice point within `10 δ_s^(2/3)` of `∓θ_s`
belongs to `P_s(θ)`. -/
@[expose] def ScalePropF (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) : Prop :=
  ∀ θ : ℝ, ∀ k ∈ shiftedLattice (cumShift H.l_seq s),
    min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))
      (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s)) <
      10 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) → k ∈ H.P_set θ s

theorem scalePropF_def (H : ScaleHierarchy d) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (s : ℕ) :
    ScalePropF H ω γ ε₀ s ↔
      ∀ θ : ℝ, ∀ k ∈ shiftedLattice (cumShift H.l_seq s),
        min (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) + H.θ_seq s))
          (torusComplexNorm (((θ + realDotOmega k ω : ℝ) : ℂ) - H.θ_seq s)) <
          10 * (deltaSeq γ ε₀ s) ^ ((2 : ℝ) / 3) → k ∈ H.P_set θ s := Iff.rfl

/-- Complete multiscale induction statement `P_s` (`s ≥ 1`), bundling `(a)_s` through `(f)_s`. -/
structure SatisfiesPAtScale (H : ScaleHierarchy d) (R : ℝ) (v : ℂ → ℂ) (ω : Fin d → ℝ)
    (φ : (Fin d → ℤ) → ℂ) (ε E : ℂ) (τ γ ε₀ α₁ : ℝ) (s : ℕ) : Prop where
  /-- Scale positivity `1 ≤ s`. -/
  one_le : 1 ≤ s
  /-- Property `(a)_s`. -/
  propA : ScalePropA H ω τ γ ε₀ s
  /-- Property `(b)_s`. -/
  propB : ScalePropB H ω γ ε₀ s
  /-- Property `(c)_s`. -/
  propC : ScalePropC H ω γ ε₀ s
  /-- Property `(d)_s`. -/
  propD : ScalePropD H R v ω φ ε E γ ε₀ s
  /-- Property `(e)_s`. -/
  propE : ScalePropE H v ω φ ε E γ ε₀ α₁ s
  /-- Property `(f)_s`. -/
  propF : ScalePropF H ω γ ε₀ s

/-- Two `ScaleHierarchy` structures agree up to scale `s` if they coincide on `θ_seq`, `B_tpl`,
`Btilde_tpl`, `A_tpl`, and `P_set` for indices `≤ s` and on `l_seq` for indices `< s`. -/
structure ScaleHierarchy.AgreesUpTo (H₁ H₂ : ScaleHierarchy d) (s : ℕ) : Prop where
  /-- Equality of `θ_seq` up to `s`. -/
  θ_eq : ∀ t ≤ s, H₁.θ_seq t = H₂.θ_seq t
  /-- Equality of `l_seq` strictly below `s`. -/
  l_eq : ∀ i < s, H₁.l_seq i = H₂.l_seq i
  /-- Equality of `B_tpl` up to `s`. -/
  B_eq : ∀ t ≤ s, H₁.B_tpl t = H₂.B_tpl t
  /-- Equality of `Btilde_tpl` up to `s`. -/
  Btilde_eq : ∀ t ≤ s, H₁.Btilde_tpl t = H₂.Btilde_tpl t
  /-- Equality of `A_tpl` up to `s`. -/
  A_eq : ∀ t ≤ s, H₁.A_tpl t = H₂.A_tpl t
  /-- Equality of `P_set` up to `s`. -/
  P_eq : ∀ θ : ℝ, ∀ t ≤ s, H₁.P_set θ t = H₂.P_set θ t

/-- Reflexivity of `ScaleHierarchy.AgreesUpTo`. -/
theorem ScaleHierarchy.agreesUpTo_refl (H : ScaleHierarchy d) (s : ℕ) : H.AgreesUpTo H s :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Symmetry of `ScaleHierarchy.AgreesUpTo`. -/
theorem ScaleHierarchy.agreesUpTo_symm {H₁ H₂ : ScaleHierarchy d} {s : ℕ}
    (h : H₁.AgreesUpTo H₂ s) : H₂.AgreesUpTo H₁ s :=
  ⟨fun t ht ↦ (h.θ_eq t ht).symm, fun i hi ↦ (h.l_eq i hi).symm, fun t ht ↦ (h.B_eq t ht).symm,
    fun t ht ↦ (h.Btilde_eq t ht).symm, fun t ht ↦ (h.A_eq t ht).symm,
    fun θ t ht ↦ (h.P_eq θ t ht).symm⟩

/-- Downward monotonicity of `ScaleHierarchy.AgreesUpTo` in the scale bound. -/
theorem ScaleHierarchy.agreesUpTo_mono {H₁ H₂ : ScaleHierarchy d} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    (h : H₁.AgreesUpTo H₂ s₂) : H₁.AgreesUpTo H₂ s₁ :=
  ⟨fun t ht ↦ h.θ_eq t (ht.trans hle), fun i hi ↦ h.l_eq i (hi.trans_le hle),
    fun t ht ↦ h.B_eq t (ht.trans hle), fun t ht ↦ h.Btilde_eq t (ht.trans hle),
    fun t ht ↦ h.A_eq t (ht.trans hle), fun θ t ht ↦ h.P_eq θ t (ht.trans hle)⟩

/-- Updating a `ScaleHierarchy` at scale `s + 1` preserves all data up to scale `s`. -/
theorem ScaleHierarchy.agreesUpTo_updateAt (H : ScaleHierarchy d) (s : ℕ) (θ_next : ℂ)
    (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
    (P_next : ℝ → Set (Fin d → ℝ)) :
    H.AgreesUpTo (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next) s :=
  ⟨fun t ht ↦ by simp [ScaleHierarchy.updateAt, show t ≠ s + 1 by omega],
   fun i hi ↦ by simp [ScaleHierarchy.updateAt, show i ≠ s by omega],
   fun t ht ↦ by simp [ScaleHierarchy.updateAt, show t ≠ s + 1 by omega],
   fun t ht ↦ by simp [ScaleHierarchy.updateAt, show t ≠ s + 1 by omega],
   fun t ht ↦ by simp [ScaleHierarchy.updateAt, show t ≠ s + 1 by omega],
   fun θ t ht ↦ by simp [ScaleHierarchy.updateAt, show t ≠ s + 1 by omega]⟩

/-- Hierarchies agreeing up to scale `s` have identical cumulative shifts `cumShift` at `t ≤ s`. -/
theorem cumShift_eq_of_agreesUpTo {H₁ H₂ : ScaleHierarchy d} {s t : ℕ} (ht : t ≤ s)
    (h : H₁.AgreesUpTo H₂ s) : cumShift H₁.l_seq t = cumShift H₂.l_seq t :=
  Finset.sum_congr rfl fun i hi ↦ h.l_eq i ((Finset.mem_range.mp hi).trans_le ht)

/-- Hierarchies agreeing up to scale `s` have identical integer blocks, diameters, and resonant sets
at all scales `t ≤ s`. -/
theorem blocks_and_q_eq_of_agreesUpTo {H₁ H₂ : ScaleHierarchy d} {s t : ℕ} (ht : t ≤ s)
    (h : H₁.AgreesUpTo H₂ s) (ω : Fin d → ℝ) (γ ε₀ : ℝ) (θ : ℝ) :
    omegaBlock H₁ t = omegaBlock H₂ t ∧ omegaTildeBlock H₁ t = omegaTildeBlock H₂ t ∧
    coreBlock H₁ t = coreBlock H₂ t ∧ zetaSeq H₁ t = zetaSeq H₂ t ∧
    zetaTildeSeq H₁ t = zetaTildeSeq H₂ t ∧ QPlus H₁ ω γ ε₀ θ t = QPlus H₂ ω γ ε₀ θ t ∧
    QMinus H₁ ω γ ε₀ θ t = QMinus H₂ ω γ ε₀ θ t ∧ QSet H₁ ω γ ε₀ θ t = QSet H₂ ω γ ε₀ θ t ∧
    QtildePlus H₁ ω γ ε₀ θ t = QtildePlus H₂ ω γ ε₀ θ t ∧
    QtildeMinus H₁ ω γ ε₀ θ t = QtildeMinus H₂ ω γ ε₀ θ t := by
  have hθ := h.θ_eq t ht; have hB := h.B_eq t ht
  have hBt := h.Btilde_eq t ht; have hA := h.A_eq t ht; have hP := h.P_eq θ t ht
  exact ⟨by ext k n; simp [omegaBlock, hB], by ext k n; simp [omegaTildeBlock, hBt],
    by ext k n; simp [coreBlock, hA], by simp [zetaSeq, hB], by simp [zetaTildeSeq, hBt],
    by simp [QPlus, hP, hθ], by simp [QMinus, hP, hθ], by simp [QSet, QPlus, QMinus, hP, hθ],
    by simp [QtildePlus, hP, hθ], by simp [QtildeMinus, hP, hθ]⟩

/-- Congruence of `IsGoodAtScale` at `t ≤ s` under `ScaleHierarchy.AgreesUpTo`. -/
theorem IsGoodAtScale.congr {H₁ H₂ : ScaleHierarchy d} {s t : ℕ} (ht : t ≤ s)
    (h : H₁.AgreesUpTo H₂ s) {ω : Fin d → ℝ} {γ ε₀ : ℝ} {θ : ℝ} {Λ : Finset (Fin d → ℤ)} :
    IsGoodAtScale H₁ ω γ ε₀ t θ Λ ↔ IsGoodAtScale H₂ ω γ ε₀ t θ Λ := by
  have hbt := blocks_and_q_eq_of_agreesUpTo ht h ω γ ε₀ θ
  simp only [IsGoodAtScale, h.P_eq θ t ht, hbt.2.1, hbt.2.2.2.2.2.2.2.1]
  refine and_congr (forall₂_congr fun s' hs' ↦ ?_) Iff.rfl
  have hs'1 : s' + 1 ≤ s := by omega
  have hbs' := blocks_and_q_eq_of_agreesUpTo (hs'.le.trans ht) h ω γ ε₀ θ
  have hbs'1 := blocks_and_q_eq_of_agreesUpTo hs'1 h ω γ ε₀ θ
  rw [hbs'.2.2.2.2.2.2.2.1, h.P_eq θ (s' + 1) hs'1, hbs'.2.1, hbs'1.1, hbs'1.2.1]

private lemma templateSchurMat_stats_congr {Bt₁ Bt₂ A₁ A₂ : Finset (Fin d → ℝ)}
    (hBt : Bt₁ = Bt₂) (hA : A₁ = A₂) (v : ℂ → ℂ) (ω : Fin d → ℝ) (φ : (Fin d → ℤ) → ℂ)
    (ε E z : ℂ) :
    (blockOpMat (Bt₁ \ A₁) v ω E ε (liftHopping φ) z).det =
      (blockOpMat (Bt₂ \ A₂) v ω E ε (liftHopping φ) z).det ∧
    (∀ k, rectMatDiagSup (schurComplement (blockOpMat ((Bt₁ \ A₁) ∪ A₁) v ω E ε (liftHopping φ) z))
        k = rectMatDiagSup
          (schurComplement (blockOpMat ((Bt₂ \ A₂) ∪ A₂) v ω E ε (liftHopping φ) z)) k) ∧
    (schurComplement (blockOpMat ((Bt₁ \ A₁) ∪ A₁) v ω E ε (liftHopping φ) z)).det =
      (schurComplement (blockOpMat ((Bt₂ \ A₂) ∪ A₂) v ω E ε (liftHopping φ) z)).det := by
  subst hBt; subst hA; exact ⟨rfl, fun _ ↦ rfl, rfl⟩

private lemma satisfiesPAtScale_imp_of_agreesUpTo {H₁ H₂ : ScaleHierarchy d} {s t : ℕ} (ht : t ≤ s)
    (h : H₁.AgreesUpTo H₂ s) {R : ℝ} {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    {ε E : ℂ} {τ γ ε₀ α₁ : ℝ} (hP : SatisfiesPAtScale H₁ R v ω φ ε E τ γ ε₀ α₁ t) :
    SatisfiesPAtScale H₂ R v ω φ ε E τ γ ε₀ α₁ t := by
  have ht1 := hP.one_le; have hpred : t - 1 ≤ s := by omega
  have hθt := h.θ_eq t ht; have hθp := h.θ_eq (t - 1) hpred; have hlp := h.l_eq (t - 1) (by omega)
  have hBt := h.B_eq t ht; have hBtt := h.Btilde_eq t ht; have hAt := h.A_eq t ht
  have hcum := cumShift_eq_of_agreesUpTo ht h
  have hb (θ : ℝ) := blocks_and_q_eq_of_agreesUpTo ht h ω γ ε₀ θ
  have hbp (θ : ℝ) := blocks_and_q_eq_of_agreesUpTo hpred h ω γ ε₀ θ
  have hc1 : IsCaseC1At H₂ ω τ γ ε₀ 0 (t - 1) → IsCaseC1At H₁ ω τ γ ε₀ 0 (t - 1) := by
    simp only [IsCaseC1At, (hbp 0).2.2.2.2.2.1, (hbp 0).2.2.2.2.2.2.2.2.2]; exact id
  have hc2 : IsCaseC2At H₂ ω τ γ ε₀ 0 (t - 1) → IsCaseC2At H₁ ω τ γ ε₀ 0 (t - 1) := by
    simp only [IsCaseC2At, (hbp 0).2.2.2.2.2.1, (hbp 0).2.2.2.2.2.2.2.2.2]; exact id
  have hsc (z : ℂ) := templateSchurMat_stats_congr hBtt hAt v ω φ ε E z
  refine ⟨ht1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun θ ↦ by rw [← h.P_eq θ t ht, ← hcum]; exact hP.propA.P_sub θ,
      by rw [← hBt, ← hcum]; exact hP.propA.B_sub,
      by rw [← hBtt, ← hcum]; exact hP.propA.Btilde_sub,
      by rw [← hBt, ← hBtt]; exact hP.propA.B_sub_Btilde,
      by rw [← hBt]; exact hP.propA.B_symm,
      by rw [← hBtt]; exact hP.propA.Btilde_symm,
      fun h1 ↦ ?_, fun h2 ↦ ?_, fun θ k hk s' hs' k' hk' hne ↦ ?_,
      fun θ k hk s' hs' k' hk' hne ↦ ?_, fun θ k hk k' hk' hne ↦ ?_⟩
    · obtain ⟨h1a, h1b, h1c, h1d, h1e, h1f⟩ := hP.propA.caseC1 (hc1 h1)
      exact ⟨hlp ▸ h1a, fun θ ↦ by rw [← h.P_eq θ t ht, ← (hbp θ).2.2.2.2.2.2.2.1]; exact h1b θ,
        by rw [← hcum, ← hBt]; exact h1c, by rw [← hBt]; exact h1d,
        by rw [← hcum, ← hBtt]; exact h1e, by rw [← hBtt]; exact h1f⟩
    · obtain ⟨h2a, h2b, h2c, ⟨c, hc1', hc2', hc3'⟩, h2e, h2f, h2g, h2h⟩ :=
        hP.propA.caseC2 (hc2 h2)
      exact ⟨hlp ▸ h2a,
        fun θ ↦ by rw [← hlp, ← (hbp θ).2.2.2.2.2.1, ← (hbp θ).2.2.2.2.2.2.2.2.2]; exact h2b θ,
        fun θ ↦ by
          rw [← h.P_eq θ t ht, ← hlp, ← (hbp θ).2.2.2.2.2.2.1, ← (hbp θ).2.2.2.2.2.1]; exact h2c θ,
        ⟨c, hc1', by rwa [← hlp, ← hθp], fun θ ↦ by rw [← h.P_eq θ t ht]; exact hc3' θ⟩,
        by rw [← hcum, ← hBt]; exact h2e, by rw [← hBt]; exact h2f,
        by rw [← hcum, ← hBtt]; exact h2g, by rw [← hBtt]; exact h2h⟩
    · have hs's := hs'.le.trans ht
      rw [← h.P_eq θ t ht] at hk; rw [← h.P_eq θ s' hs's] at hk'
      rw [← (hb θ).1, ← (blocks_and_q_eq_of_agreesUpTo hs's h ω γ ε₀ θ).2.1] at hne ⊢
      exact hP.propA.nest_B θ k hk s' hs' k' hk' hne
    · have hs's := hs'.le.trans ht
      rw [← h.P_eq θ t ht] at hk; rw [← h.P_eq θ s' hs's] at hk'
      rw [← (hb θ).2.1, ← (blocks_and_q_eq_of_agreesUpTo hs's h ω γ ε₀ θ).2.1] at hne ⊢
      exact hP.propA.nest_Btilde θ k hk s' hs' k' hk' hne
    · rw [← h.P_eq θ t ht] at hk hk'
      rw [← (hb θ).2.1, ← (hb θ).2.2.2.2.1]; exact hP.propA.sep θ k hk k' hk' hne
  · intro θ k' hk'
    rw [← (hbp θ).2.2.2.2.2.2.2.1] at hk'; rw [← h.P_eq θ t ht, ← (hbp θ).2.1, ← (hb θ).1]
    exact hP.propB θ k' hk'
  · refine ⟨by rw [← hAt, ← hBt]; exact hP.propC.A_sub_B,
      by rw [← hAt]; exact hP.propC.one_le_card, by rw [← hAt]; exact hP.propC.card_le,
      by rw [← hAt]; exact hP.propC.A_symm, fun θ k hk ↦ ?_⟩
    rw [← h.P_eq θ t ht] at hk; rw [← (hb θ).2.1, ← (hb θ).2.2.1, ← IsGoodAtScale.congr hpred h]
    exact hP.propC.sdiff_good θ k hk
  · refine ⟨hθt ▸ hP.propD.θ_mem, fun hact ↦ ?_, fun hact z hz ↦ ?_, fun θ k hk h1 h2 ↦ ?_,
      fun hact ↦ ?_⟩
    · obtain ⟨dB, hd0, hsum, h4, hdom⟩ := hP.propD.schur_dom (hθp ▸ hact)
      exact ⟨dB, hd0, hAt ▸ hsum, h4, fun z hz k ↦ by
        dsimp only [templateSchurMat]
        rw [← (hsc z).2.1 k]; exact hdom z (hθt ▸ hz) k⟩
    · have hdet := hP.propD.schur_det (hθp ▸ hact) z (hθt ▸ hz)
      exact ⟨by rw [← hBtt, ← hAt]; exact hdet.1, by
        rw [← hθt]; dsimp only [templateSchurMat]; rw [← (hsc z).2.2]; exact hdet.2⟩
    · rw [← h.P_eq θ t ht] at hk; rw [← hθt] at h1 h2 ⊢; rw [← (hb θ).2.1]
      exact hP.propD.green_zero θ k hk h1 h2
    · rw [← hθt]; dsimp only [templateSchurMat]; rw [← (hsc (H₁.θ_seq t)).2.2]
      exact hP.propD.det_zero (hθp ▸ hact)
  · refine ⟨fun θ k hk hq ↦ ?_, fun θ Λ hgood ↦ ?_⟩
    · rw [← h.P_eq θ t ht] at hk; rw [← (hb θ).2.2.2.2.2.2.2.1] at hq
      rw [← (hb θ).2.1, ← (hb θ).2.2.2.1]; exact hP.propE.nonres_block θ k hk hq
    · rw [← IsGoodAtScale.congr ht h] at hgood
      rw [← (hb θ).2.2.2.1, show goodResonantSup H₂ ω θ t Λ = goodResonantSup H₁ ω θ t Λ by
        simp only [goodResonantSup, h.P_eq θ t ht, hθt, (hb θ).2.1]]
      exact hP.propE.good_set θ Λ hgood
  · intro θ k hk hlt
    rw [← h.P_eq θ t ht]; exact hP.propF θ k (hcum ▸ hk) (hθt ▸ hlt)

/-- Congruence of `SatisfiesPAtScale` at `t ≤ s` under `ScaleHierarchy.AgreesUpTo`. -/
theorem SatisfiesPAtScale.congr {H₁ H₂ : ScaleHierarchy d} {s t : ℕ} (ht : t ≤ s)
    (h : H₁.AgreesUpTo H₂ s) {R : ℝ} {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ}
    {ε E : ℂ} {τ γ ε₀ α₁ : ℝ} :
    SatisfiesPAtScale H₁ R v ω φ ε E τ γ ε₀ α₁ t ↔
      SatisfiesPAtScale H₂ R v ω φ ε E τ γ ε₀ α₁ t :=
  ⟨satisfiesPAtScale_imp_of_agreesUpTo ht h,
    satisfiesPAtScale_imp_of_agreesUpTo ht (ScaleHierarchy.agreesUpTo_symm h)⟩

/-- Inductive constructor assembling an infinite `ScaleHierarchy` satisfying `SatisfiesPAtScale`
for every `s ≥ 1` from a single-step extension property. -/
theorem exists_scaleHierarchy_of_step {R : ℝ} {v : ℂ → ℂ} {ω : Fin d → ℝ}
    {φ : (Fin d → ℤ) → ℂ} {ε E θ₀ : ℂ} {τ γ ε₀ α₁ : ℝ}
    (hStep : ∀ (s : ℕ) (H : ScaleHierarchy d), H.θ_seq 0 = θ₀ →
      (∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t) →
      ∃ (θ_next : ℂ) (l_cur : Fin d → ℤ) (B_next Btilde_next A_next : Finset (Fin d → ℝ))
        (P_next : ℝ → Set (Fin d → ℝ)),
        SatisfiesPAtScale (H.updateAt s θ_next l_cur B_next Btilde_next A_next P_next)
          R v ω φ ε E τ γ ε₀ α₁ (s + 1)) :
    ∃ H : ScaleHierarchy d, H.θ_seq 0 = θ₀ ∧
      ∀ s ≥ 1, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ s := by
  let Inv (s : ℕ) := {H : ScaleHierarchy d // H.θ_seq 0 = θ₀ ∧
    ∀ t ∈ Finset.Icc 1 s, SatisfiesPAtScale H R v ω φ ε E τ γ ε₀ α₁ t}
  have hStepT (s : ℕ) (cur : Inv s) : ∃ H' : Inv (s + 1), cur.1.AgreesUpTo H'.1 s := by
    obtain ⟨θ_n, l_c, B_n, Bt_n, A_n, P_n, hsat⟩ := hStep s cur.1 cur.2.1 cur.2.2
    have hag := cur.1.agreesUpTo_updateAt s θ_n l_c B_n Bt_n A_n P_n
    refine ⟨⟨_, (hag.θ_eq 0 (Nat.zero_le s)).symm.trans cur.2.1, fun t ht ↦ ?_⟩, hag⟩
    rcases Nat.lt_or_eq_of_le (Finset.mem_Icc.mp ht).2 with hlt | rfl
    · exact (SatisfiesPAtScale.congr (by omega) hag).mp
        (cur.2.2 t (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by omega⟩))
    · exact hsat
  let seq : ∀ s : ℕ, Inv s :=
    Nat.rec ⟨ScaleHierarchy.base θ₀, rfl, fun _ ht ↦ by simp at ht⟩
      fun s cur ↦ Classical.choose (hStepT s cur)
  have hseq_ag : ∀ s m : ℕ, s ≤ m → (seq s).1.AgreesUpTo (seq m).1 s := by
    intro s m hsm; induction hsm with
    | refl => exact (seq s).1.agreesUpTo_refl s
    | @step k hsk ih =>
        have hk' := ScaleHierarchy.agreesUpTo_mono hsk (Classical.choose_spec (hStepT k (seq k)))
        exact ⟨fun t ht ↦ (ih.θ_eq t ht).trans (hk'.θ_eq t ht),
          fun i hi ↦ (ih.l_eq i hi).trans (hk'.l_eq i hi),
          fun t ht ↦ (ih.B_eq t ht).trans (hk'.B_eq t ht),
          fun t ht ↦ (ih.Btilde_eq t ht).trans (hk'.Btilde_eq t ht),
          fun t ht ↦ (ih.A_eq t ht).trans (hk'.A_eq t ht),
          fun θ t ht ↦ (ih.P_eq θ t ht).trans (hk'.P_eq θ t ht)⟩
  let H_inf : ScaleHierarchy d :=
    { θ_seq := fun s ↦ (seq s).1.θ_seq s, l_seq := fun i ↦ (seq (i + 1)).1.l_seq i
      B_tpl := fun s ↦ (seq s).1.B_tpl s, Btilde_tpl := fun s ↦ (seq s).1.Btilde_tpl s
      A_tpl := fun s ↦ (seq s).1.A_tpl s, P_set := fun θ s ↦ (seq s).1.P_set θ s
      B_tpl_zero := (seq 0).1.B_tpl_zero, Btilde_tpl_zero := (seq 0).1.Btilde_tpl_zero
      A_tpl_zero := (seq 0).1.A_tpl_zero, P_set_zero := (seq 0).1.P_set_zero }
  have hag_inf (s : ℕ) : (seq s).1.AgreesUpTo H_inf s :=
    ⟨fun t ht ↦ ((hseq_ag t s ht).θ_eq t le_rfl).symm,
      fun i hi ↦ ((hseq_ag (i + 1) s (by omega)).l_eq i (Nat.lt_succ_self i)).symm,
      fun t ht ↦ ((hseq_ag t s ht).B_eq t le_rfl).symm,
      fun t ht ↦ ((hseq_ag t s ht).Btilde_eq t le_rfl).symm,
      fun t ht ↦ ((hseq_ag t s ht).A_eq t le_rfl).symm,
      fun θ t ht ↦ ((hseq_ag t s ht).P_eq θ t le_rfl).symm⟩
  exact ⟨H_inf, (seq 0).2.1, fun s hs ↦ (SatisfiesPAtScale.congr le_rfl (hag_inf s)).mp
    ((seq s).2.2 s (Finset.mem_Icc.mpr ⟨hs, le_rfl⟩))⟩

end ScaleDefs

end Papers.arxiv_2408_01913
