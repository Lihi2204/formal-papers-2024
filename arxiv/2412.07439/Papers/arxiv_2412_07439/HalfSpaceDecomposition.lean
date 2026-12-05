module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439,
   https://arxiv.org/abs/2412.07439, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07439.HalfSpaceProperties

/-!
# Dyadic Cell Decomposition, Cell-Clipping Errata, and Companion-Slice Estimates

Formalizes the Section 2 dyadic sub-cube and anisotropic $t$-interval cells
$\mathcal{Q}_{j,k}^{i,\ell}$ (`paperPrismCell`), reusable volume, horizontal-norm, and anisotropic
neighborhood bounds on transverse dyadic sub-cubes (`dyadicSubCube`), both Section 2 source-errata
witnesses (`not_lemma_2_1_unrestricted_ell` and `empty_halfSpaceClass_zero`), and the sharp
repaired companion-slice estimate `lemma_2_1` for interior vertical intervals with exact constants
`halfSpaceR1`, `halfSpaceR2`, and `halfSpaceS`.

## Main declarations

- `Papers.arxiv_2412_07439.halfSpaceR1`, `Papers.arxiv_2412_07439.halfSpaceR2`,
  `Papers.arxiv_2412_07439.halfSpaceS`, `Papers.arxiv_2412_07439.halfSpaceSPart`
- `Papers.arxiv_2412_07439.HorizCubeIdx`, `Papers.arxiv_2412_07439.cubeClass`,
  `Papers.arxiv_2412_07439.dyadicSubCube`, `Papers.arxiv_2412_07439.vertInterval`,
  `Papers.arxiv_2412_07439.paperBaseCell`, `Papers.arxiv_2412_07439.paperPrismCell`
- `Papers.arxiv_2412_07439.not_lemma_2_1_unrestricted_ell`,
  `Papers.arxiv_2412_07439.empty_halfSpaceClass_zero`, `Papers.arxiv_2412_07439.lemma_2_1`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 2 (`\label{lemma 2.1}`, lines 473–506):
    `Papers.arxiv_2412_07439.paperPrismCell`, `Papers.arxiv_2412_07439.lemma_2_1`.

## Formalization Notes

- In `arXiv:2412.07439` Section 2 (lines 473–483 & 504–506), at $j = 0$ the class index range
  $1 \le k \le 2^{j-1} = 1/2$ is empty (`empty_halfSpaceClass_zero`), and for $j \ge 3$ with $k$
  not dividing $2^{2j-1}$ there exist boundary-straddling $\ell \in \mathbb{Z}$ where
  $\mathcal{A}_j \cap \mathcal{Q}_{j,k}^{i,\ell}$ is nonempty while clipping by $(-\rho^2/2,
  \rho^2/2)$ makes $|\mathcal{A}_{j+m} \cap \mathcal{Q}_{j,k}^{i,\ell}| < S x_1^{Q-1} \|z\|$
  (`not_lemma_2_1_unrestricted_ell`). Repaired via interior $I_{j,k}^\ell$ (`lemma_2_1`) and the
  uniform-$t$ refined partition in `HalfSpaceHardy.lean`; see `README.md`
  (`## Formalization Notes`).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

section PaperCellsAndLemma21
variable {n : ℕ}

/-- Korányi distance constant $R_1(n) = 2\sqrt{2}(n^2 + n + 2)^{1/4} + 1$. -/
noncomputable def halfSpaceR1 (n : ℕ) : ℝ :=
  2 * Real.sqrt 2 * ((n : ℝ) ^ 2 + n + 2) ^ (1 / 4 : ℝ) + 1

/-- Horizontal increment constant $R_2(n) = 2\sqrt{2n} + 1$. -/
noncomputable def halfSpaceR2 (n : ℕ) : ℝ := 2 * Real.sqrt (2 * n) + 1

/-- Companion-slice volume constant $S(n, m) = 2^{-m - 1} / \sqrt{2n}$. -/
noncomputable def halfSpaceS (n m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℤ) - 1) / Real.sqrt (2 * n)

/-- Companion-slice volume constant $S_{\mathrm{part}}(n, m) = S(n, m) / 2^{2n}$ for the refined
uniform-$t$ partition. -/
noncomputable def halfSpaceSPart (n m : ℕ) : ℝ := halfSpaceS n m / 2 ^ (2 * n)

/-- Definitional unfolding of `halfSpaceSPart`. -/
theorem halfSpaceSPart_def (n m : ℕ) : halfSpaceSPart n m = halfSpaceS n m / 2 ^ (2 * n) := by rfl

/-- Strict positivity of `halfSpaceR1 n`. -/
theorem halfSpaceR1_pos (n : ℕ) : 0 < halfSpaceR1 n := by unfold halfSpaceR1; positivity

/-- Strict positivity of `halfSpaceR2 n`. -/
theorem halfSpaceR2_pos (n : ℕ) : 0 < halfSpaceR2 n := by unfold halfSpaceR2; positivity

/-- Strict positivity of `halfSpaceS n m` for $n \ge 1$. -/
theorem halfSpaceS_pos [NeZero n] (m : ℕ) : 0 < halfSpaceS n m := by
  unfold halfSpaceS; have : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n); positivity

/-- Strict positivity of `halfSpaceSPart n m` for $n \ge 1$. -/
theorem halfSpaceSPart_pos [NeZero n] (m : ℕ) : 0 < halfSpaceSPart n m := by
  unfold halfSpaceSPart; have := halfSpaceS_pos (n := n) m; positivity

/-- Integer multi-index `({i : Fin n // i.1 ≠ 0} → ℤ) × (Fin n → ℤ)` for transverse horizontal
dyadic sub-cubes. -/
abbrev HorizCubeIdx (n : ℕ) : Type := ({i : Fin n // i.1 ≠ 0} → ℤ) × (Fin n → ℤ)

/-- One-dimensional integer shell index `max (a + 1) (-a)` as a natural number ($\ge 1$). -/
def coordShell (a : ℤ) : ℕ := (max (a + 1) (-a)).toNat

private theorem one_le_coordShell (a : ℤ) : 1 ≤ coordShell a := by unfold coordShell; omega
private theorem coe_coordShell (a : ℤ) : (coordShell a : ℤ) = max (a + 1) (-a) := by
  unfold coordShell; omega
private theorem coordShell_le_iff {a : ℤ} {M : ℕ} :
    coordShell a ≤ M ↔ -(M : ℤ) ≤ a ∧ a < (M : ℤ) := by unfold coordShell; omega

private theorem abs_lt_coordShell_mul {a : ℤ} {δ u : ℝ} (hδ : 0 < δ)
    (hu : u ∈ Set.Ioo ((a : ℝ) * δ) (((a : ℝ) + 1) * δ)) :
    (coordShell a - 1 : ℝ) * δ < |u| ∧ |u| < (coordShell a : ℝ) * δ := by
  have hc : (coordShell a : ℝ) = max ((a : ℝ) + 1) (-(a : ℝ)) := by exact_mod_cast coe_coordShell a
  refine ⟨?_, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rcases le_or_gt 0 a with ha | ha
    · have hs : (coordShell a : ℝ) = (a : ℝ) + 1 := by
        exact_mod_cast (show (coordShell a : ℤ) = a + 1 by rw [coe_coordShell]; omega)
      rw [show (coordShell a - 1 : ℝ) = a by linarith]; exact hu.1.trans_le (le_abs_self u)
    · have hs : (coordShell a : ℝ) = -(a : ℝ) := by
        exact_mod_cast (show (coordShell a : ℤ) = -a by rw [coe_coordShell]; omega)
      rw [show (coordShell a - 1 : ℝ) = -((a : ℝ) + 1) by linarith, neg_mul]
      exact (neg_lt_neg hu.2).trans_le (neg_le_abs u)
  · have : -(coordShell a : ℝ) ≤ a := by rw [hc]; linarith [le_max_right ((a : ℝ) + 1) (-(a : ℝ))]
    nlinarith [hu.1]
  · have : (a : ℝ) + 1 ≤ coordShell a := by rw [hc]; exact le_max_left _ _
    nlinarith [hu.2]

/-- Shell class $k = \max_r \mathrm{coordShell}(c_r) \ge 1$ of a transverse sub-cube index `c`. -/
def cubeClass (c : HorizCubeIdx n) : ℕ :=
  (Finset.univ : Finset ({i : Fin n // i.1 ≠ 0} ⊕ Fin n)).sup
    (Sum.elim (fun i ↦ coordShell (c.1 i)) (fun j ↦ coordShell (c.2 j)))

/-- For $n \ge 1$, every `c : HorizCubeIdx n` has `1 ≤ cubeClass c`. -/
theorem one_le_cubeClass [NeZero n] (c : HorizCubeIdx n) : 1 ≤ cubeClass c :=
  (one_le_coordShell (c.2 0)).trans
    (Finset.le_sup (f := Sum.elim (fun i ↦ coordShell (c.1 i)) (fun j ↦ coordShell (c.2 j)))
      (Finset.mem_univ (Sum.inr 0)))

/-- `cubeClass c ≤ M` holds iff every coordinate of `c` lies in `[-M, M)`. -/
theorem cubeClass_le_iff {c : HorizCubeIdx n} {M : ℕ} :
    cubeClass c ≤ M ↔
      (∀ i : {i : Fin n // i.1 ≠ 0}, -(M : ℤ) ≤ c.1 i ∧ c.1 i < M) ∧
        ∀ j : Fin n, -(M : ℤ) ≤ c.2 j ∧ c.2 j < M := by
  simp only [cubeClass, Finset.sup_le_iff, Finset.mem_univ, forall_true_left, Sum.forall,
    Sum.elim_inl, Sum.elim_inr, coordShell_le_iff]

/-- Open transverse dyadic sub-cube of side length `δ` indexed by `c : HorizCubeIdx n`. -/
def dyadicSubCube (δ : ℝ) (c : HorizCubeIdx n) :
    Set (({i : Fin n // i.1 ≠ 0} → ℝ) × (Fin n → ℝ)) :=
  {w | (∀ i, w.1 i ∈ Set.Ioo ((c.1 i : ℝ) * δ) (((c.1 i : ℝ) + 1) * δ)) ∧
    ∀ j, w.2 j ∈ Set.Ioo ((c.2 j : ℝ) * δ) (((c.2 j : ℝ) + 1) * δ)}

/-- Definitional unfolding of `dyadicSubCube`. -/
theorem dyadicSubCube_def (δ : ℝ) (c : HorizCubeIdx n) :
    dyadicSubCube δ c =
      {w | (∀ i, w.1 i ∈ Set.Ioo ((c.1 i : ℝ) * δ) (((c.1 i : ℝ) + 1) * δ)) ∧
        ∀ j, w.2 j ∈ Set.Ioo ((c.2 j : ℝ) * δ) (((c.2 j : ℝ) + 1) * δ)} := by rfl

@[simp, grind =] theorem mem_dyadicSubCube_iff {δ : ℝ} {c : HorizCubeIdx n}
    {w : ({i : Fin n // i.1 ≠ 0} → ℝ) × (Fin n → ℝ)} :
    w ∈ dyadicSubCube δ c ↔
      (∀ i, w.1 i ∈ Set.Ioo ((c.1 i : ℝ) * δ) (((c.1 i : ℝ) + 1) * δ)) ∧
        ∀ j, w.2 j ∈ Set.Ioo ((c.2 j : ℝ) * δ) (((c.2 j : ℝ) + 1) * δ) := by rfl

/-- Open vertical interval $I_{j,k}^\ell = (\ell k \rho^2 / 2^{2j}, (\ell + 1) k \rho^2 / 2^{2j})$.
-/
noncomputable def vertInterval (ρ : ℝ) (j k : ℕ) (ℓ : ℤ) : Set ℝ :=
  Set.Ioo ((ℓ : ℝ) * k * ρ ^ 2 / 2 ^ (2 * j)) (((ℓ : ℝ) + 1) * k * ρ ^ 2 / 2 ^ (2 * j))

/-- Definitional unfolding of `vertInterval`. -/
theorem vertInterval_def (ρ : ℝ) (j k : ℕ) (ℓ : ℤ) :
    vertInterval ρ j k ℓ = Set.Ioo ((ℓ : ℝ) * k * ρ ^ 2 / 2 ^ (2 * j))
      (((ℓ : ℝ) + 1) * k * ρ ^ 2 / 2 ^ (2 * j)) := by rfl

/-- Base cell $E_{j,k}^{i,\ell} = L_{j,k}^i \times I_{j,k}^\ell \subseteq \Omega_{x_1}$ at dyadic
scale $\rho / 2^j$. -/
noncomputable def paperBaseCell (ρ : ℝ) (j k : ℕ) (c : HorizCubeIdx n) (ℓ : ℤ) :
    Set (HorizBase n) :=
  {q | (q.1, q.2.1) ∈ dyadicSubCube (ρ / 2 ^ j) c ∧ q.2.2 ∈ vertInterval ρ j k ℓ}

/-- Prism cell $\mathcal{Q}_{j,k}^{i,\ell} = \mathcal{Q}(E_{j,k}^{i,\ell}, \rho)$. -/
noncomputable def paperPrismCell [NeZero n] (ρ : ℝ) (j k : ℕ) (c : HorizCubeIdx n) (ℓ : ℤ) :
    Set (HeisenbergGroupN n) := halfSpacePrism (paperBaseCell ρ j k c ℓ) ρ

/-- Definitional unfolding of `paperPrismCell`. -/
theorem paperPrismCell_def [NeZero n] (ρ : ℝ) (j k : ℕ) (c : HorizCubeIdx n) (ℓ : ℤ) :
    paperPrismCell ρ j k c ℓ = halfSpacePrism (paperBaseCell ρ j k c ℓ) ρ := by rfl

/-- Exact Lebesgue volume of a coordinate box with $x_1 \in [a_0, b_0)$, transverse coordinates in
`dyadicSubCube δ c`, and vertical coordinate in `(t₁, t₂)`. -/
theorem volume_slice_dyadicSubCube_box [NeZero n] {a₀ b₀ δ : ℝ} (t₁ t₂ : ℝ)
    (ha₀ : a₀ ≤ b₀) (hδ : 0 ≤ δ) (c : HorizCubeIdx n) :
    volume {ξ : HeisenbergGroupN n | ξ.x 0 ∈ Set.Ico a₀ b₀ ∧
        ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube δ c ∧ ξ.τ ∈ Set.Ioo t₁ t₂} =
      ENNReal.ofReal ((b₀ - a₀) * δ ^ (2 * n - 1) * (t₂ - t₁)) := by
  classical
  let A : Fin n → Set ℝ := fun i ↦ if hi : i.1 = 0 then Set.Ico a₀ b₀
    else Set.Ioo ((c.1 ⟨i, hi⟩ : ℝ) * δ) (((c.1 ⟨i, hi⟩ : ℝ) + 1) * δ)
  let B : Fin n → Set ℝ := fun j ↦ Set.Ioo ((c.2 j : ℝ) * δ) (((c.2 j : ℝ) + 1) * δ)
  have hset : {ξ : HeisenbergGroupN n | ξ.x 0 ∈ Set.Ico a₀ b₀ ∧
      ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube δ c ∧ ξ.τ ∈ Set.Ioo t₁ t₂} =
      {ξ | (∀ i, ξ.x i ∈ A i) ∧ (∀ j, ξ.y j ∈ B j) ∧ ξ.τ ∈ Set.Ioo t₁ t₂} := by
    ext ξ; simp only [Set.mem_ofPred_eq, baseProj_def, dyadicSubCube, A, B]
    refine ⟨fun ⟨hx0, ⟨hx, hy⟩, hτ⟩ ↦ ⟨fun i ↦ ?_, hy, hτ⟩,
      fun ⟨hx, hy, hτ⟩ ↦ ⟨by simpa using hx 0, ⟨fun i ↦ by simpa [i.2] using hx i.1, hy⟩, hτ⟩⟩
    split_ifs with hi
    · have hi0 : i = 0 := Fin.ext (by rw [hi, Fin.val_zero])
      exact hi0 ▸ hx0
    · exact hx ⟨i, hi⟩
  have hA_er : ∀ i ∈ (Finset.univ : Finset (Fin n)).erase 0, volume (A i) = ENNReal.ofReal δ := by
    intro i hi
    have hne : i.1 ≠ 0 := fun h0 ↦
      Finset.ne_of_mem_erase hi (Fin.ext (by rw [h0, Fin.val_zero]))
    simp only [A, hne, ↓reduceDIte, Real.volume_Ioo]; congr 1; ring
  have hprodA : (∏ i : Fin n, volume (A i)) =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal δ ^ (n - 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n)),
      show volume (A 0) = ENNReal.ofReal (b₀ - a₀) by simp [A, Real.volume_Ico],
      Finset.prod_congr rfl hA_er, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
  have hB_vol : ∀ j : Fin n, volume (B j) = ENNReal.ofReal δ := fun j ↦ by
    simp only [B, Real.volume_Ioo]; congr 1; ring
  have hprodB : (∏ j : Fin n, volume (B j)) = ENNReal.ofReal δ ^ n := by simp [hB_vol]
  have hn0 : 0 < n := NeZero.pos n
  rw [hset, volume_box, hprodA, hprodB, Real.volume_Ioo, mul_assoc (ENNReal.ofReal (b₀ - a₀)),
    ← pow_add, show (n - 1) + n = 2 * n - 1 by omega, ← ENNReal.ofReal_pow hδ,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr ha₀),
    ← ENNReal.ofReal_mul (mul_nonneg (sub_nonneg.mpr ha₀) (pow_nonneg hδ _))]

/-- Any `dyadicSubCube δ c` with `cubeClass c ≤ M` and `M * δ = ρ / 2` lies inside `baseCube n ρ`.
-/
theorem dyadicSubCube_subset_baseCube {ρ δ : ℝ} {M : ℕ} (hδ : 0 < δ)
    (hMδ : (M : ℝ) * δ = ρ / 2) {c : HorizCubeIdx n} (hc : cubeClass c ≤ M) :
    dyadicSubCube δ c ⊆ baseCube n ρ := by
  obtain ⟨hcx, hcy⟩ := cubeClass_le_iff.mp hc
  rintro w ⟨hwx, hwy⟩; rw [baseCube_def]
  refine ⟨fun i ↦ abs_lt.mpr ⟨?_, ?_⟩, fun j ↦ abs_lt.mpr ⟨?_, ?_⟩⟩
  · have h1 : -(M : ℝ) ≤ c.1 i := by exact_mod_cast (hcx i).1
    linarith [(hwx i).1, mul_le_mul_of_nonneg_right h1 hδ.le]
  · have h1 : (c.1 i : ℝ) + 1 ≤ M := by exact_mod_cast Int.add_one_le_of_lt (hcx i).2
    linarith [(hwx i).2, mul_le_mul_of_nonneg_right h1 hδ.le]
  · have h1 : -(M : ℝ) ≤ c.2 j := by exact_mod_cast (hcy j).1
    linarith [(hwy j).1, mul_le_mul_of_nonneg_right h1 hδ.le]
  · have h1 : (c.2 j : ℝ) + 1 ≤ M := by exact_mod_cast Int.add_one_le_of_lt (hcy j).2
    linarith [(hwy j).2, mul_le_mul_of_nonneg_right h1 hδ.le]

/-- Lower bound on `‖horizProj ξ‖` for points in `dyadicSubCube δ c` with `ρ / 2^(j+1) ≤ ξ.x 0`. -/
theorem norm_horizProj_ge_of_dyadicSubCube [NeZero n] {ρ δ : ℝ} {j : ℕ}
    (hδ_pos : 0 < δ) (c : HorizCubeIdx n) {ξ : HeisenbergGroupN n}
    (hx_lo : ρ / 2 ^ (j + 1) ≤ ξ.x 0)
    (hw : ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube δ c) :
    (if cubeClass c = 1 then ρ / 2 ^ (j + 1) else (cubeClass c - 1 : ℝ) * δ) ≤ ‖horizProj ξ‖ := by
  rw [baseProj_def] at hw; dsimp only at hw
  split_ifs with hk1
  · exact hx_lo.trans (x_zero_le_norm_horizProj ξ)
  · obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨Sum.inr 0, Finset.mem_univ _⟩
      (Sum.elim (fun i ↦ coordShell (c.1 i)) (fun j ↦ coordShell (c.2 j)))
    rcases s with i | r
    · have hcs : cubeClass c = coordShell (c.1 i) := hs
      have hlt := hcs ▸ (abs_lt_coordShell_mul hδ_pos (hw.1 i)).1
      have hx_i : |ξ.x i.1| ≤ ‖ξ.x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ.x i.1
      exact hlt.le.trans (hx_i.trans (le_of_sq_le_sq
        (by rw [norm_horizProj_sq]; linarith [sq_nonneg ‖ξ.y‖]) (norm_nonneg _)))
    · have hcs : cubeClass c = coordShell (c.2 r) := hs
      have hlt := hcs ▸ (abs_lt_coordShell_mul hδ_pos (hw.2 r)).1
      have hy_r : |ξ.y r| ≤ ‖ξ.y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ.y r
      exact hlt.le.trans (hy_r.trans (le_of_sq_le_sq
        (by rw [norm_horizProj_sq]; linarith [sq_nonneg ‖ξ.x‖]) (norm_nonneg _)))

/-- Upper bound `‖horizProj ξ‖ ≤ √(2 * n) * (cubeClass c * ρ / 2^j)` on `dyadicSubCube δ c`. -/
theorem norm_horizProj_le_of_dyadicSubCube [NeZero n] {ρ δ : ℝ} {j : ℕ}
    (hρ : 0 < ρ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ ρ / 2 ^ j) (c : HorizCubeIdx n)
    {ξ : HeisenbergGroupN n} (hx_nn : 0 ≤ ξ.x 0) (hx_hi : ξ.x 0 ≤ ρ / 2 ^ j)
    (hw : ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube δ c) :
    ‖horizProj ξ‖ ≤ Real.sqrt (2 * n) * ((cubeClass c : ℝ) * ρ / 2 ^ j) := by
  rw [baseProj_def] at hw; dsimp only at hw
  have hk_real : (1 : ℝ) ≤ cubeClass c := Nat.one_le_cast.mpr (one_le_cubeClass c)
  let B : ℝ := (cubeClass c : ℝ) * ρ / 2 ^ j
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have hx_le : ∀ i : Fin n, ξ.x i ^ 2 ≤ B ^ 2 := fun i ↦ by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    by_cases hi : i.1 = 0
    · have hi0 : i = 0 := Fin.ext (by rw [hi, Fin.val_zero])
      rw [hi0, abs_of_nonneg hx_nn]
      exact hx_hi.trans (by
        dsimp only [B]; rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith)
    · have hcs : (coordShell (c.1 ⟨i, hi⟩) : ℝ) ≤ cubeClass c := by
        exact_mod_cast Finset.le_sup (f := Sum.elim (fun q ↦ coordShell (c.1 q))
          (fun q ↦ coordShell (c.2 q))) (Finset.mem_univ (Sum.inl ⟨i, hi⟩))
      exact (abs_lt_coordShell_mul hδ_pos (hw.1 ⟨i, hi⟩)).2.le.trans
        ((by gcongr : (coordShell (c.1 ⟨i, hi⟩) : ℝ) * δ ≤ (cubeClass c : ℝ) * (ρ / 2 ^ j)).trans_eq
          (mul_div_assoc _ _ _).symm)
  have hy_le : ∀ r : Fin n, ξ.y r ^ 2 ≤ B ^ 2 := fun r ↦ by
    rw [← sq_abs]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    have hcs : (coordShell (c.2 r) : ℝ) ≤ cubeClass c := by
      exact_mod_cast Finset.le_sup (f := Sum.elim (fun q ↦ coordShell (c.1 q))
        (fun q ↦ coordShell (c.2 q))) (Finset.mem_univ (Sum.inr r))
    exact (abs_lt_coordShell_mul hδ_pos (hw.2 r)).2.le.trans
      ((by gcongr : (coordShell (c.2 r) : ℝ) * δ ≤ (cubeClass c : ℝ) * (ρ / 2 ^ j)).trans_eq
        (mul_div_assoc _ _ _).symm)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hB_nn)
  rw [norm_horizProj_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    mul_pow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.norm_eq_abs, sq_abs]
  have hsx : ∑ i : Fin n, ξ.x i ^ 2 ≤ n * B ^ 2 := by
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hx_le i
  have hsy : ∑ r : Fin n, ξ.y r ^ 2 ≤ n * B ^ 2 := by
    simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hy_le r
  linarith

/-- Anisotropic neighborhood membership `ξ' ∈ halfSpaceNghd (halfSpaceR1 n) (halfSpaceR2 n) ξ` for
points `ξ, ξ'` sharing a transverse `dyadicSubCube δ c` and vertical interval of length at most
`k * ρ^2 / 2^(2*j)`. -/
theorem mem_halfSpaceNghd_of_same_cell [NeZero n] {ρ δ t₁ t₂ : ℝ} {j k m : ℕ}
    (hρ : 0 < ρ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ ρ / 2 ^ j) (hδ_ge : ρ / 2 ^ (j + 1) ≤ δ)
    (c : HorizCubeIdx n) (hc : cubeClass c = k) (ht_len : t₂ - t₁ ≤ (k : ℝ) * ρ ^ 2 / 2 ^ (2 * j))
    {ξ ξ' : HeisenbergGroupN n} (hx_lo : ρ / 2 ^ (j + 1) ≤ ξ.x 0)
    (hx'_pos : 0 < ξ'.x 0) (hx'_hi : ξ'.x 0 < ρ / 2 ^ (j + m)) (hx_hi : ξ.x 0 < ρ / 2 ^ j)
    (hw : ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube δ c)
    (hw' : ((baseProj ξ').1, (baseProj ξ').2.1) ∈ dyadicSubCube δ c)
    (hτ : ξ.τ ∈ Set.Ioo t₁ t₂) (hτ' : ξ'.τ ∈ Set.Ioo t₁ t₂) :
    ξ' ∈ halfSpaceNghd (halfSpaceR1 n) (halfSpaceR2 n) ξ := by
  have hk_ge : 1 ≤ k := hc ▸ one_le_cubeClass c
  have hz_low : (if k = 1 then ρ / 2 ^ (j + 1) else (k - 1 : ℝ) * δ) ≤ ‖horizProj ξ‖ :=
    hc ▸ norm_horizProj_ge_of_dyadicSubCube hδ_pos c hx_lo hw
  clear hc
  rw [baseProj_def] at hw hw'; dsimp only at hw hw'
  have hx₁_pos : 0 < ξ.x 0 := (by positivity : 0 < ρ / 2 ^ (j + 1)).trans_le hx_lo
  have hz_pos : 0 < ‖horizProj ξ‖ := hx₁_pos.trans_le (x_zero_le_norm_horizProj ξ)
  let s₀ : ℝ := ρ / 2 ^ j
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hs₀_le : s₀ ≤ 2 * ξ.x 0 := by
    dsimp only [s₀]; linarith [show ρ / 2 ^ j = 2 * (ρ / 2 ^ (j + 1)) by ring]
  have hdiff_sq : ‖horizProj ξ' - horizProj ξ‖ ^ 2 ≤ 2 * n * s₀ ^ 2 := by
    rw [show horizProj ξ' - horizProj ξ = horizProj (ξ⁻¹ * ξ') by
      rw [horizProj_mul, horizProj_inv, neg_add_eq_sub], norm_horizProj_sq,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hx_d : ∀ i : Fin n, ‖(ξ⁻¹ * ξ').x i‖ ^ 2 ≤ s₀ ^ 2 := fun i ↦ by
      simp only [mul_x, inv_x, PiLp.add_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
      rw [sq_le_sq, abs_of_pos hs₀_pos]; refine abs_le.mpr ?_
      by_cases hi : i.1 = 0
      · have hi0 : i = 0 := Fin.ext (by rw [hi, Fin.val_zero])
        rw [hi0]
        have hx'_lt : ξ'.x 0 < s₀ := hx'_hi.trans_le (div_le_div_of_nonneg_left hρ.le
          (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j m)))
        exact ⟨by dsimp only [s₀] at *; linarith, by dsimp only [s₀] at *; linarith⟩
      · have h1 := hw.1 ⟨i, hi⟩; have h2 := hw'.1 ⟨i, hi⟩
        exact ⟨by dsimp only [s₀] at *; linarith [h1.1, h1.2, h2.1, h2.2, hδ_le],
          by dsimp only [s₀] at *; linarith [h1.1, h1.2, h2.1, h2.2, hδ_le]⟩
    have hy_d : ∀ r : Fin n, ‖(ξ⁻¹ * ξ').y r‖ ^ 2 ≤ s₀ ^ 2 := fun r ↦ by
      simp only [mul_y, inv_y, PiLp.add_apply, PiLp.neg_apply, Real.norm_eq_abs, sq_abs]
      rw [sq_le_sq, abs_of_pos hs₀_pos]
      have h1 := hw.2 r; have h2 := hw'.2 r
      exact abs_le.mpr ⟨by dsimp only [s₀] at *; linarith [h1.1, h1.2, h2.1, h2.2, hδ_le],
        by dsimp only [s₀] at *; linarith [h1.1, h1.2, h2.1, h2.2, hδ_le]⟩
    have hsx : ∑ i : Fin n, ‖(ξ⁻¹ * ξ').x i‖ ^ 2 ≤ n * s₀ ^ 2 := by
      simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hx_d i
    have hsy : ∑ r : Fin n, ‖(ξ⁻¹ * ξ').y r‖ ^ 2 ≤ n * s₀ ^ 2 := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hy_d r
    linarith
  have hdiff_norm : ‖horizProj ξ' - horizProj ξ‖ ≤ Real.sqrt (2 * n) * s₀ :=
    le_of_sq_le_sq (hdiff_sq.trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]))
      (by positivity)
  have hR2_lt : ‖horizProj ξ' - horizProj ξ‖ < halfSpaceR2 n * ξ.x 0 := calc
    ‖horizProj ξ' - horizProj ξ‖ ≤ Real.sqrt (2 * n) * s₀ := hdiff_norm
    _ ≤ Real.sqrt (2 * n) * (2 * ξ.x 0) := by gcongr
    _ < halfSpaceR2 n * ξ.x 0 := by unfold halfSpaceR2; nlinarith [Real.sqrt_nonneg (2 * n)]
  have h2j : (2 : ℝ) ^ (2 * j) = (2 ^ j) ^ 2 := by rw [mul_comm 2 j, pow_mul]
  have hτ_sq : (ξ'.τ - ξ.τ) ^ 2 ≤ (k : ℝ) ^ 2 * s₀ ^ 4 := by
    have hle : |ξ'.τ - ξ.τ| ≤ (k : ℝ) * s₀ ^ 2 :=
      (abs_sub_le_iff.mpr ⟨by linarith [hτ.1, hτ'.2], by linarith [hτ'.1, hτ.2]⟩).trans
        (ht_len.trans_eq (by dsimp only [s₀]; rw [div_pow, h2j, mul_div_assoc]))
    exact (sq_abs _).symm.trans_le ((pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by ring))
  have hs₀_sq : s₀ ^ 2 ≤ 4 * (ξ.x 0) ^ 2 := by nlinarith [hs₀_pos]
  have hs₀4_and_k : s₀ ^ 4 ≤ 16 * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 ∧
      (k : ℝ) ^ 2 * s₀ ^ 4 ≤ 64 * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
    by_cases hk1 : k = 1
    · simp only [hk1, ↓reduceIte, Nat.cast_one, one_pow, one_mul] at hz_low ⊢
      have hz_sq : s₀ ^ 2 ≤ 4 * ‖horizProj ξ‖ ^ 2 := by
        have : s₀ ≤ 2 * ‖horizProj ξ‖ := by
          dsimp only [s₀]; linarith [show ρ / 2 ^ j = 2 * (ρ / 2 ^ (j + 1)) by ring]
        nlinarith [hs₀_pos]
      have h4 : s₀ ^ 4 ≤ 16 * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
        linarith [mul_le_mul hs₀_sq hz_sq (by positivity) (by positivity),
          show s₀ ^ 4 = s₀ ^ 2 * s₀ ^ 2 by ring]
      exact ⟨h4, h4.trans (by nlinarith [sq_nonneg (ξ.x 0), sq_nonneg ‖horizProj ξ‖])⟩
    · simp only [hk1, ↓reduceIte] at hz_low
      have hk2 : (2 : ℝ) ≤ k := Nat.ofNat_le_cast.mpr (by omega : 2 ≤ k)
      have hs₀_k : ((k : ℝ) - 1) * s₀ ≤ 2 * ‖horizProj ξ‖ := calc
        ((k : ℝ) - 1) * s₀ = 2 * (((k : ℝ) - 1) * (ρ / 2 ^ (j + 1))) := by dsimp [s₀]; ring
        _ ≤ 2 * (((k : ℝ) - 1) * δ) := by gcongr; linarith
        _ ≤ 2 * ‖horizProj ξ‖ := by gcongr
      have hs₀_k_sq : ((k : ℝ) - 1) ^ 2 * s₀ ^ 2 ≤ 4 * ‖horizProj ξ‖ ^ 2 := by
        have := pow_le_pow_left₀ (mul_nonneg (by linarith) hs₀_pos.le) hs₀_k 2
        linarith [show (((k : ℝ) - 1) * s₀) ^ 2 = ((k : ℝ) - 1) ^ 2 * s₀ ^ 2 by ring,
          show (2 * ‖horizProj ξ‖) ^ 2 = 4 * ‖horizProj ξ‖ ^ 2 by ring]
      have h4 : s₀ ^ 4 ≤ 16 * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
        have h1 : s₀ ^ 2 ≤ ((k : ℝ) - 1) ^ 2 * s₀ ^ 2 :=
          le_mul_of_one_le_left (by positivity) (by nlinarith)
        linarith [mul_le_mul hs₀_sq (h1.trans hs₀_k_sq) (by positivity) (by positivity),
          show s₀ ^ 4 = s₀ ^ 2 * s₀ ^ 2 by ring]
      have hk4 : (k : ℝ) ^ 2 * s₀ ^ 4 ≤ 64 * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
        have hk_le : (k : ℝ) ^ 2 ≤ 4 * ((k : ℝ) - 1) ^ 2 := by linarith [sq_nonneg ((k : ℝ) - 2)]
        have h1 : (k : ℝ) ^ 2 * s₀ ^ 2 ≤ 16 * ‖horizProj ξ‖ ^ 2 :=
          (mul_le_mul_of_nonneg_right hk_le (sq_nonneg s₀)).trans (by linarith [hs₀_k_sq])
        linarith [mul_le_mul hs₀_sq h1 (by positivity) (by positivity),
          show (k : ℝ) ^ 2 * s₀ ^ 4 = s₀ ^ 2 * ((k : ℝ) ^ 2 * s₀ ^ 2) by ring]
      exact ⟨h4, hk4⟩
  have hd4 : dist ξ ξ' ^ 4 ≤ 64 * ((n : ℝ) ^ 2 + n + 2) * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
    have hbase := dist_comm ξ ξ' ▸ dist_pow_four_le ξ ξ'
    have hz4 : ‖horizProj ξ' - horizProj ξ‖ ^ 4 ≤ 4 * (n : ℝ) ^ 2 * s₀ ^ 4 := by
      linarith [pow_le_pow_left₀ (by positivity) hdiff_sq 2,
        show (2 * (n : ℝ) * s₀ ^ 2) ^ 2 = 4 * (n : ℝ) ^ 2 * s₀ ^ 4 by ring]
    have h_n2 : 4 * (n : ℝ) ^ 2 * s₀ ^ 4 ≤ 64 * (n : ℝ) ^ 2 * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hs₀4_and_k.1 (show 0 ≤ 4 * (n : ℝ) ^ 2 by positivity)]
    have h_n1 : 8 * ‖horizProj ξ‖ ^ 2 * ‖horizProj ξ' - horizProj ξ‖ ^ 2 ≤
        64 * (n : ℝ) * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := calc
      8 * ‖horizProj ξ‖ ^ 2 * ‖horizProj ξ' - horizProj ξ‖ ^ 2
          ≤ 8 * ‖horizProj ξ‖ ^ 2 * (2 * n * s₀ ^ 2) := by gcongr
        _ = 16 * n * ‖horizProj ξ‖ ^ 2 * s₀ ^ 2 := by ring
        _ ≤ 16 * n * ‖horizProj ξ‖ ^ 2 * (4 * (ξ.x 0) ^ 2) := by gcongr
        _ = 64 * (n : ℝ) * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by ring
    linarith [hs₀4_and_k.2]
  let A : ℝ := 2 * Real.sqrt 2 * ((n : ℝ) ^ 2 + n + 2) ^ (1 / 4 : ℝ) *
    Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖
  have hA4 : A ^ 4 = 64 * ((n : ℝ) ^ 2 + n + 2) * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
    dsimp only [A]
    have h2 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
    have h4 : (((n : ℝ) ^ 2 + n + 2) ^ (1 / 4 : ℝ)) ^ 4 = (n : ℝ) ^ 2 + n + 2 := by
      rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]; norm_num
    have hx4 : Real.sqrt (ξ.x 0) ^ 4 = (ξ.x 0) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hx₁_pos.le]
    have hz4' : Real.sqrt ‖horizProj ξ‖ ^ 4 = ‖horizProj ξ‖ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hz_pos.le]
    calc (2 * Real.sqrt 2 * ((n : ℝ) ^ 2 + n + 2) ^ (1 / 4 : ℝ) *
            Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖) ^ 4
        = 2 ^ 4 * Real.sqrt 2 ^ 4 * (((n : ℝ) ^ 2 + n + 2) ^ (1 / 4 : ℝ)) ^ 4 *
            Real.sqrt (ξ.x 0) ^ 4 * Real.sqrt ‖horizProj ξ‖ ^ 4 := by ring
      _ = 64 * ((n : ℝ) ^ 2 + n + 2) * (ξ.x 0) ^ 2 * ‖horizProj ξ‖ ^ 2 := by
          rw [h2, h4, hx4, hz4']; ring
  have hd_le_A : dist ξ ξ' ≤ A := by
    by_contra hgt
    linarith [pow_lt_pow_left₀ (not_le.mp hgt) (by dsimp only [A]; positivity)
      (by norm_num : 4 ≠ 0)]
  rw [mem_halfSpaceNghd_iff]
  refine ⟨(hd_le_A.trans_lt (lt_add_of_pos_right A
    (b := Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖) (by positivity))).trans_eq
    (by dsimp only [A, halfSpaceR1]; ring), hR2_lt⟩

/-- At $j = 0$, the class index set $\{k \in \mathbb{N} : 1 \le k \le 2^{j-1}\}$ (evaluated with
real exponent $j - 1 = -1$) is empty. -/
theorem empty_halfSpaceClass_zero :
    {k : ℕ | 1 ≤ k ∧ (k : ℝ) ≤ (2 : ℝ) ^ ((0 : ℤ) - 1)} = ∅ := by
  ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hk1; have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1; norm_num; linarith

private theorem xSlice_inter_paperPrismCell_eq [NeZero n] {ρ t_lo t_hi : ℝ} (hρ : 0 < ρ)
    {j k : ℕ} {c : HorizCubeIdx n} {ℓ : ℤ} (hsub : dyadicSubCube (ρ / 2 ^ j) c ⊆ baseCube n ρ)
    (ht : vertInterval ρ j k ℓ ∩ Set.Ioo (-(ρ ^ 2 / 2)) (ρ ^ 2 / 2) = Set.Ioo t_lo t_hi)
    (j' : ℕ) :
    xSlice ρ j' ∩ paperPrismCell ρ j k c ℓ =
      {ξ : HeisenbergGroupN n | ξ.x 0 ∈ Set.Ico (ρ / 2 ^ (j' + 1)) (ρ / 2 ^ j') ∧
        ((baseProj ξ).1, (baseProj ξ).2.1) ∈ dyadicSubCube (ρ / 2 ^ j) c ∧
        ξ.τ ∈ Set.Ioo t_lo t_hi} := by
  ext ξ; rw [Set.mem_inter_iff, mem_xSlice_iff hρ, paperPrismCell_def, mem_halfSpacePrism_iff]
  simp only [Set.mem_ofPred_eq, Set.mem_Ico, paperBaseCell, baseBox_def, baseProj_def]
  refine ⟨fun ⟨⟨⟨_, hτ_box⟩, hx_lo, hx_hi⟩, ⟨⟨hw_s, hτ_v⟩, _, _⟩⟩ ↦
      ⟨⟨hx_lo, hx_hi⟩, hw_s, ht ▸ ⟨hτ_v, abs_lt.mp hτ_box⟩⟩,
    fun ⟨⟨hx_lo, hx_hi⟩, hw_s, hτ_m⟩ ↦ ?_⟩
  have hτ_b := ht.symm ▸ hτ_m
  exact ⟨⟨⟨hsub hw_s, abs_lt.mpr hτ_b.2⟩, hx_lo, hx_hi⟩,
    ⟨⟨hw_s, hτ_b.1⟩, (by positivity : 0 < ρ / 2 ^ (j' + 1)).trans_le hx_lo,
      hx_hi.trans_le (div_le_self hρ.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))⟩⟩

/-- Boundary-clipping counterexample: for every $n \ge 1$, $\rho > 0$, and $m \in \mathbb{N}$, there
exist $j \ge 3$, $k \in [1, 2^{j-1}]$, a sub-cube index `c` of class $k$, and $\ell \in \mathbb{Z}$
such that `xSlice ρ j ∩ paperPrismCell ρ j k c ℓ` is nonempty yet its companion slice at height
$j + m$ fails the lower volume bound `halfSpaceS n m * x₁^(Q - 1) * ‖z‖`. -/
theorem not_lemma_2_1_unrestricted_ell [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) (m : ℕ) :
    ∃ j ≥ 3, ∃ k ∈ Set.Icc 1 (2 ^ (j - 1)), ∃ c : HorizCubeIdx n, cubeClass c = k ∧
      ∃ ℓ : ℤ, (xSlice ρ j ∩ paperPrismCell ρ j k c ℓ).Nonempty ∧
        ∃ ξ ∈ xSlice ρ j ∩ paperPrismCell ρ j k c ℓ,
          volume (xSlice ρ (j + m) ∩ paperPrismCell ρ j k c ℓ) <
            ENNReal.ofReal (halfSpaceS n m * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖) := by
  let j : ℕ := 2 * n + 5
  have hj1 : j - 1 = 2 * n + 4 := by dsimp only [j]; omega
  let k : ℕ := 2 ^ (j - 1) - 1
  have hpow_ge : 16 ≤ 2 ^ (j - 1) := by
    rw [hj1]; exact (by norm_num : 16 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hk_mem : k ∈ Set.Icc 1 (2 ^ (j - 1)) := ⟨by dsimp only [k]; omega, Nat.sub_le _ _⟩
  let c : HorizCubeIdx n := (fun _ ↦ (k : ℤ) - 1, fun _ ↦ (k : ℤ) - 1)
  have hc_class : cubeClass c = k := le_antisymm
    (cubeClass_le_iff.mpr ⟨fun _ ↦ by dsimp [c]; omega, fun _ ↦ by dsimp [c]; omega⟩)
    ((show coordShell ((k : ℤ) - 1) = k by have := hk_mem.1; unfold coordShell; omega) ▸
      Finset.le_sup (f := Sum.elim (fun i ↦ coordShell (c.1 i)) (fun r ↦ coordShell (c.2 r)))
        (Finset.mem_univ (Sum.inr 0)))
  let ℓ : ℤ := (2 : ℤ) ^ j + 2
  have hk_c : (k : ℝ) = (2 : ℝ) ^ (j - 1) - 1 := by
    dsimp only [k]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ (j - 1)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hℓk : (ℓ : ℝ) * k = (2 : ℝ) ^ (2 * j - 1) - 2 := by
    have hℓ_c : (ℓ : ℝ) = (2 : ℝ) ^ j + 2 := by dsimp only [ℓ]; push_cast; ring
    have hp : (2 : ℝ) ^ j * (2 : ℝ) ^ (j - 1) = (2 : ℝ) ^ (2 * j - 1) := by
      rw [← pow_add]; congr 1; omega
    have hj_s : (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
    rw [hℓ_c, hk_c]; linear_combination hp - hj_s
  let δ : ℝ := ρ / 2 ^ j
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let t_lo : ℝ := ((ℓ : ℝ) * k * ρ ^ 2) / 2 ^ (2 * j)
  let t_hi : ℝ := ρ ^ 2 / 2
  have ht_lo_eq : t_lo = t_hi - 2 * ρ ^ 2 / 2 ^ (2 * j) := by
    dsimp only [t_lo, t_hi]; rw [hℓk, show (2 : ℝ) ^ (2 * j) = 2 * (2 : ℝ) ^ (2 * j - 1) by
      conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega, pow_succ']]; field_simp
  have ht_lt : t_lo < t_hi := by
    rw [ht_lo_eq]; linarith [show 0 < 2 * ρ ^ 2 / 2 ^ (2 * j) by positivity]
  have ht_inter : vertInterval ρ j k ℓ ∩ Set.Ioo (-(ρ ^ 2 / 2)) (ρ ^ 2 / 2) =
      Set.Ioo t_lo t_hi := by
    ext τ; simp only [vertInterval_def, Set.mem_inter_iff, Set.mem_Ioo, t_lo, t_hi]
    have h_pos_lk : (0 : ℝ) < (ℓ : ℝ) * k := by
      rw [hℓk]; linarith [show (4 : ℝ) ≤ (2 : ℝ) ^ (2 * j - 1) from
        (by norm_num : (4 : ℝ) ≤ 2 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by omega))]
    have h_neg : -(ρ ^ 2 / 2) < ((ℓ : ℝ) * k * ρ ^ 2) / 2 ^ (2 * j) :=
      lt_trans (b := 0) (by linarith [sq_pos_of_pos hρ]) (by positivity)
    have h_above : ρ ^ 2 / 2 < (((ℓ : ℝ) + 1) * k * ρ ^ 2) / 2 ^ (2 * j) := by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by dsimp only [k]; omega)
      have h1 : (2 : ℝ) ^ (2 * j - 1) < ((ℓ : ℝ) + 1) * k := by nlinarith [hℓk]
      rw [show ρ ^ 2 / 2 = (2 : ℝ) ^ (2 * j - 1) * ρ ^ 2 / 2 ^ (2 * j) by
        rw [show (2 : ℝ) ^ (2 * j) = 2 * (2 : ℝ) ^ (2 * j - 1) by
          conv_lhs => rw [show 2 * j = (2 * j - 1) + 1 by omega, pow_succ']]; field_simp]
      gcongr
    exact ⟨fun ⟨⟨h1, _⟩, ⟨_, h4⟩⟩ ↦ ⟨by simpa [mul_div_assoc] using h1, h4⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨by simpa [mul_div_assoc] using h1, h2.trans h_above⟩,
        ⟨h_neg.trans (by simpa [mul_div_assoc] using h1), h2⟩⟩⟩
  have hsub_cube : dyadicSubCube δ c ⊆ baseCube n ρ := dyadicSubCube_subset_baseCube hδ_pos
    (by dsimp only [δ]; rw [show (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ'], Nat.cast_pow, Nat.cast_ofNat]
        field_simp) (hc_class ▸ hk_mem.2)
  have hcell_eq := xSlice_inter_paperPrismCell_eq hρ hsub_cube ht_inter
  let u₀ : ℝ := ((k : ℝ) - 1 / 2) * δ
  let ξ₀ : HeisenbergGroupN n :=
    ⟨WithLp.toLp 2 (fun i ↦ if i.1 = 0 then 3 / 4 * δ else u₀),
      WithLp.toLp 2 (fun _ ↦ u₀), (t_lo + t_hi) / 2⟩
  have hξ₀_mem : ξ₀ ∈ xSlice ρ j ∩ paperPrismCell ρ j k c ℓ := by
    rw [hcell_eq j]
    refine ⟨⟨?_, ?_⟩, ⟨fun i ↦ ?_, fun _ ↦ ?_⟩,
      by dsimp only [ξ₀]; exact ⟨by linarith, by linarith⟩⟩
    · simp only [ξ₀, Fin.val_zero, ↓reduceIte, δ]
      rw [show ρ / 2 ^ (j + 1) = 1 / 2 * (ρ / 2 ^ j) by ring]; linarith
    · simp only [ξ₀, Fin.val_zero, ↓reduceIte, δ]; linarith
    · simp only [baseProj_def, ξ₀, i.2, ↓reduceIte, c, u₀, Set.mem_Ioo]
      push_cast; exact ⟨by nlinarith, by nlinarith⟩
    · simp only [baseProj_def, ξ₀, c, u₀, Set.mem_Ioo]
      push_cast; exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨j, by dsimp [j]; omega, k, hk_mem, c, hc_class, ℓ, ⟨ξ₀, hξ₀_mem⟩, ξ₀, hξ₀_mem, ?_⟩
  rw [hcell_eq (j + m), volume_slice_dyadicSubCube_box t_lo t_hi (div_le_div_of_nonneg_left hρ.le
    (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))) hδ_pos.le c]
  have hn0 : 0 < n := NeZero.pos n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hx₀_ge : 1 / 2 * δ ≤ ξ₀.x 0 := by simp only [ξ₀, Fin.val_zero, ↓reduceIte]; linarith
  have hx₀_pos : 0 < ξ₀.x 0 := (by positivity : 0 < 1 / 2 * δ).trans_le hx₀_ge
  have hz₀_ge : Real.sqrt n * u₀ ≤ ‖horizProj ξ₀‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_horizProj_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hy_sq : ‖ξ₀.y‖ ^ 2 = n * u₀ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [ξ₀]
    linarith [sq_nonneg ‖ξ₀.x‖]
  have hrhs_pos : 0 < halfSpaceS n m * (ξ₀.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ₀‖ := by
    have : 0 < halfSpaceS n m := halfSpaceS_pos m
    have : 0 < ‖horizProj ξ₀‖ := hx₀_pos.trans_le (x_zero_le_norm_horizProj ξ₀)
    positivity
  refine (ENNReal.ofReal_lt_ofReal_iff hrhs_pos).mpr ?_
  have hlhs_vol : (ρ / 2 ^ (j + m) - ρ / 2 ^ (j + m + 1)) * δ ^ (2 * n - 1) * (t_hi - t_lo) =
      2 * (2 : ℝ) ^ (-(m : ℤ) - 1) * δ ^ (2 * n + 2) := by
    have hx : ρ / 2 ^ (j + m) - ρ / 2 ^ (j + m + 1) = (2 : ℝ) ^ (-(m : ℤ) - 1) * δ := by
      dsimp only [δ]; rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_one, pow_add,
        pow_succ]; field_simp; ring
    have h2j : (2 : ℝ) ^ (2 * j) = (2 ^ j) ^ 2 := by rw [mul_comm 2 j, pow_mul]
    have ht : t_hi - t_lo = 2 * δ ^ 2 := by
      rw [ht_lo_eq]; dsimp only [δ]; rw [div_pow, h2j]; ring
    have hd : δ * δ ^ (2 * n - 1) * δ ^ 2 = δ ^ (2 * n + 2) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hx, ht]; linear_combination 2 * (2 : ℝ) ^ (-(m : ℤ) - 1) * hd
  have hk_big : (2 : ℝ) ^ (2 * n + 3) ≤ (k : ℝ) - 1 / 2 := by
    have hk_eq : (k : ℝ) = 2 * (2 : ℝ) ^ (2 * n + 3) - 1 := by
      rw [hk_c, hj1, show 2 * n + 4 = (2 * n + 3) + 1 by omega, pow_succ']
    linarith [(by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 3 ≤ 2 * n + 3))]
  rw [hlhs_vol]; unfold halfSpaceS
  have hsqrt_div : Real.sqrt n / Real.sqrt (2 * n) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_mul zero_le_two, mul_comm (Real.sqrt 2), ← div_div,
      div_self (Real.sqrt_pos.mpr hn_pos).ne']
  have hx_pow : (1 / 2 * δ) ^ (2 * n + 1) ≤ (ξ₀.x 0) ^ (homDimNat n - 1) :=
    pow_le_pow_left₀ (by positivity) hx₀_ge (2 * n + 1)
  have hu₀_ge : (2 : ℝ) ^ (2 * n + 3) * δ ≤ u₀ := by dsimp only [u₀]; gcongr
  have hprod_ge : 4 / Real.sqrt 2 * (2 : ℝ) ^ (-(m : ℤ) - 1) * δ ^ (2 * n + 2) ≤
      (2 : ℝ) ^ (-(m : ℤ) - 1) / Real.sqrt (2 * n) *
        (ξ₀.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ₀‖ := by
    calc 4 / Real.sqrt 2 * (2 : ℝ) ^ (-(m : ℤ) - 1) * δ ^ (2 * n + 2)
        = (2 : ℝ) ^ (-(m : ℤ) - 1) * (Real.sqrt n / Real.sqrt (2 * n)) *
            ((1 / 2 * δ) ^ (2 * n + 1) * ((2 : ℝ) ^ (2 * n + 3) * δ)) := by
          rw [hsqrt_div, mul_pow, one_div_pow, show (2 : ℝ) ^ (2 * n + 3) =
            4 * (2 : ℝ) ^ (2 * n + 1) by
              rw [show 2 * n + 3 = (2 * n + 1) + 2 by omega, pow_add]; ring]
          have h2ne : (2 : ℝ) ^ (2 * n + 1) ≠ 0 := by positivity
          have hexp : δ ^ (2 * n + 1) * δ = δ ^ (2 * n + 2) := by rw [← pow_succ]
          field_simp; linear_combination 4 * (2 : ℝ) ^ (-(m : ℤ) - 1) * hexp.symm
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) * (Real.sqrt n / Real.sqrt (2 * n)) *
            ((ξ₀.x 0) ^ (homDimNat n - 1) * u₀) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hx_pow hu₀_ge (by positivity) (pow_nonneg hx₀_pos.le _)) (by positivity)
      _ = (2 : ℝ) ^ (-(m : ℤ) - 1) / Real.sqrt (2 * n) *
            (ξ₀.x 0) ^ (homDimNat n - 1) * (Real.sqrt n * u₀) := by ring
      _ ≤ (2 : ℝ) ^ (-(m : ℤ) - 1) / Real.sqrt (2 * n) *
            (ξ₀.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ₀‖ :=
          mul_le_mul_of_nonneg_left hz₀_ge
            (mul_nonneg (by positivity) (pow_nonneg hx₀_pos.le _))
  have h2_lt : 2 < 4 / Real.sqrt 2 := by
    rw [lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
    linarith [(Real.sqrt_lt' zero_lt_two).mpr (by norm_num : (2 : ℝ) < 2 ^ 2)]
  exact (by gcongr : 2 * (2 : ℝ) ^ (-(m : ℤ) - 1) * δ ^ (2 * n + 2) <
    4 / Real.sqrt 2 * (2 : ℝ) ^ (-(m : ℤ) - 1) * δ ^ (2 * n + 2)).trans_le hprod_ge

/-- Algebraic volume-matching identity relating `halfSpaceS n m` to the product of companion-slice
side lengths. -/
theorem halfSpaceS_volume_identity [NeZero n] (ρ : ℝ) (j k m : ℕ) :
    halfSpaceS n m * (ρ / 2 ^ j) ^ (2 * n + 1) *
        (Real.sqrt (2 * n) * ((k : ℝ) * (ρ / 2 ^ j))) =
      (ρ / 2 ^ (j + m + 1)) * (ρ / 2 ^ j) ^ (2 * n - 1) * ((k : ℝ) * ρ ^ 2 / 2 ^ (2 * j)) := by
  unfold halfSpaceS
  have hn0 : 0 < n := NeZero.pos n
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hsqrt_ne : Real.sqrt (2 * n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h1 : ρ / 2 ^ (j + m + 1) = (2 : ℝ) ^ (-(m : ℤ) - 1) * (ρ / 2 ^ j) := by
    rw [zpow_sub₀ two_ne_zero, zpow_neg, zpow_natCast, zpow_one, pow_add, pow_succ]
    field_simp; ring
  have h2j : (2 : ℝ) ^ (2 * j) = (2 ^ j) ^ 2 := by rw [mul_comm 2 j, pow_mul]
  have h2 : (k : ℝ) * ρ ^ 2 / 2 ^ (2 * j) = (k : ℝ) * (ρ / 2 ^ j) ^ 2 := by
    rw [div_pow, h2j, mul_div_assoc]
  rw [h1, h2]
  generalize ρ / 2 ^ j = s₀
  have h3 : s₀ ^ (2 * n + 1) * s₀ = s₀ * s₀ ^ (2 * n - 1) * s₀ ^ 2 := by
    rw [← pow_succ, ← pow_succ', ← pow_add]; congr 1; omega
  have h4 : (2 : ℝ) ^ (-(m : ℤ) - 1) / Real.sqrt (2 * n) * Real.sqrt (2 * n) =
      (2 : ℝ) ^ (-(m : ℤ) - 1) := div_mul_cancel₀ _ hsqrt_ne
  calc (2 : ℝ) ^ (-(m : ℤ) - 1) / Real.sqrt (2 * n) * s₀ ^ (2 * n + 1) *
          (Real.sqrt (2 * n) * (k * s₀))
      = ((2 : ℝ) ^ (-(m : ℤ) - 1) / Real.sqrt (2 * n) * Real.sqrt (2 * n)) *
          k * (s₀ ^ (2 * n + 1) * s₀) := by ring
    _ = (2 : ℝ) ^ (-(m : ℤ) - 1) * s₀ * s₀ ^ (2 * n - 1) * (k * s₀ ^ 2) := by
        rw [h4, h3]; ring

/-- Sharp companion-slice neighborhood inclusion and volume lower bound for interior vertical
intervals $I_{j,k}^\ell \subseteq (-\rho^2/2, \rho^2/2)$ ($j \ge 1$, $1 \le k \le 2^{j-1}$) with
the exact constants `halfSpaceR1 n`, `halfSpaceR2 n`, and `halfSpaceS n m`. -/
theorem lemma_2_1 [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) {j k m : ℕ} (hj : 1 ≤ j)
    (hk : k ∈ Set.Icc 1 (2 ^ (j - 1))) {c : HorizCubeIdx n} (hc : cubeClass c = k)
    {ℓ : ℤ} (hℓ : vertInterval ρ j k ℓ ⊆ Set.Ioo (-(ρ ^ 2 / 2)) (ρ ^ 2 / 2)) :
    (∀ ξ ∈ xSlice ρ j ∩ paperPrismCell ρ j k c ℓ,
      xSlice ρ (j + m) ∩ paperPrismCell ρ j k c ℓ ⊆
          halfSpaceNghd (halfSpaceR1 n) (halfSpaceR2 n) ξ ∩ truncHalfSpace ρ ∧
        ENNReal.ofReal (halfSpaceS n m * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖) ≤
          volume (xSlice ρ (j + m) ∩ paperPrismCell ρ j k c ℓ)) ∧
      volume (xSlice ρ j ∩ paperPrismCell ρ j k c ℓ) =
        (2 : ℝ≥0∞) ^ m * volume (xSlice ρ (j + m) ∩ paperPrismCell ρ j k c ℓ) := by
  let δ : ℝ := ρ / 2 ^ j
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let t₁ : ℝ := (ℓ : ℝ) * k * ρ ^ 2 / 2 ^ (2 * j)
  let t₂ : ℝ := ((ℓ : ℝ) + 1) * k * ρ ^ 2 / 2 ^ (2 * j)
  have ht_diff : t₂ - t₁ = (k : ℝ) * ρ ^ 2 / 2 ^ (2 * j) := by dsimp only [t₁, t₂]; ring
  have hsub_cube : dyadicSubCube δ c ⊆ baseCube n ρ := dyadicSubCube_subset_baseCube hδ_pos
    (by dsimp only [δ]; rw [show (2 : ℝ) ^ j = 2 * (2 : ℝ) ^ (j - 1) by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ'], Nat.cast_pow, Nat.cast_ofNat]
        field_simp) (hc ▸ hk.2)
  have hcell_eq := xSlice_inter_paperPrismCell_eq hρ hsub_cube
    (inter_eq_left.mpr hℓ : vertInterval ρ j k ℓ ∩ _ = Set.Ioo t₁ t₂)
  have hvol : ∀ j' : ℕ, volume (xSlice ρ j' ∩ paperPrismCell ρ j k c ℓ) =
      ENNReal.ofReal ((ρ / 2 ^ (j' + 1)) * δ ^ (2 * n - 1) * ((k : ℝ) * ρ ^ 2 / 2 ^ (2 * j))) := by
    intro j'
    rw [hcell_eq j', volume_slice_dyadicSubCube_box t₁ t₂ (div_le_div_of_nonneg_left hρ.le
      (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))) hδ_pos.le c, ht_diff]
    congr 1; rw [show ρ / 2 ^ j' - ρ / 2 ^ (j' + 1) = ρ / 2 ^ (j' + 1) by rw [pow_succ]; ring]
  have hδ_ge : ρ / 2 ^ (j + 1) ≤ δ := div_le_div_of_nonneg_left hρ.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ j))
  refine ⟨fun ξ hξ ↦ ⟨fun ξ' hξ' ↦ ?_, ?_⟩, ?_⟩
  · have hξ_b := (hcell_eq j).subset hξ; have hξ'_b := (hcell_eq (j + m)).subset hξ'
    exact ⟨mem_halfSpaceNghd_of_same_cell hρ hδ_pos le_rfl hδ_ge c hc ht_diff.le hξ_b.1.1
      ((by positivity : 0 < ρ / 2 ^ (j + m + 1)).trans_le hξ'_b.1.1) hξ'_b.1.2 hξ_b.1.2
      hξ_b.2.1 hξ'_b.2.1 hξ_b.2.2 hξ'_b.2.2, xSlice_subset_truncHalfSpace hρ.le (j + m) hξ'.1⟩
  · have hξ_b := (hcell_eq j).subset hξ
    have hx_pos : 0 < ξ.x 0 := (by positivity : 0 < ρ / 2 ^ (j + 1)).trans_le hξ_b.1.1
    have hz_hi : ‖horizProj ξ‖ ≤ Real.sqrt (2 * n) * ((k : ℝ) * δ) := by
      simpa [hc, δ, mul_div_assoc] using norm_horizProj_le_of_dyadicSubCube hρ hδ_pos le_rfl c
        hx_pos.le hξ_b.1.2.le hξ_b.2.1
    have hx_pow : (ξ.x 0) ^ (homDimNat n - 1) ≤ δ ^ (2 * n + 1) :=
      pow_le_pow_left₀ hx_pos.le hξ_b.1.2.le (2 * n + 1)
    rw [hvol (j + m)]; refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hx_pow (halfSpaceS_pos m).le) hz_hi
      (norm_nonneg _) (by have := halfSpaceS_pos (n := n) m; positivity)).trans_eq
      (halfSpaceS_volume_identity ρ j k m)
  · rw [hvol j, hvol (j + m), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [show j + m + 1 = (j + 1) + m by omega, pow_add]; field_simp; ring

end PaperCellsAndLemma21

end Papers.arxiv_2412_07439
