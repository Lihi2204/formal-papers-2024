module

public import Papers.arxiv_2408_01913.OperatorBridge

/-!
# Local-Patch Row-Gluing Operators and Full-Cover Estimates

This module formalizes the local-patch `K` & `L` row-gluing engine underlying the multiscale
Green's function estimates of `arXiv:2408.01913v1`:

Given a finite lattice subset `X ⊆ ℤ^d`, a row subset `G ⊆ X`, and a family of invertible local
patches `U l ⊆ X` (`l ∈ G`), the row-glued operators `gluingLOp G U T` (`L`) and
`gluingKOp G X U φ ε T` (`K`) satisfy the exact algebraic identity `L ∘ T_X = R_G + K` together
with explicit row-by-row Sobolev norm estimates in both the `0`-good ball regime (Case A) and the
good resonant-block regime (Case B), rows-estimate aggregation, and full-cover (`G = X`) Green's
function estimates in `0`-norm and `α`-norm.

It also defines the universal constants (`rowBoundConstA`, `rowBoundConstB`, `neumannSeriesConst`,
`gluingCoverConst`, `constructiveSmallConst`, `constructiveBlockConst`) shared with the
constructive block-inverse engine (`ConstructiveInverse.lean`), depending only on `(d, α₀, α₁)`
and independent of scale `s`, `ε`, `θ`, and `E`.

## Main declarations

- **Universal constants**: `rowBoundConstA`, `rowBoundConstB`,
  `neumannSeriesConst`, `gluingCoverConst`,
  `constructiveSmallConst`, `constructiveBlockConst`.
- **Local-patch `K` & `L` operators and algebraic identity**: `patchPerturbOp`,
  `gluingLOp`, `gluingKOp`, `inBlockOp_gluingLOp`,
  `inBlockOp_gluingKOp`, `gluing_L_comp_T_eq`.
- **Row-by-row and global gluing Sobolev bounds**: `gluing_row_bounds_zeroGood`,
  `gluing_row_bounds_block`, `gluing_sobolevNorm_bounds`,
  `greenOp_zero_bound_of_gluing_cover`, `greenOp_bounds_of_gluing_cover`.

## Source correspondence

Corresponds to `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`), Section 4.2 Step 2 & Step 3
(`\eqref{eq1}`, `\eqref{eq3}`, Theorem `\label{1g}`, lines 1200–1598), Section 4.3 Step 2 & Step 3
(`\eqref{eql1}`, Theorem `\label{s+1gt}`, lines 2295–2672), and Section 7 (the local-patch `K` &
`L` gluing estimate `\eqref{et-1}` on `\tilde{\Lambda}_N''`, lines 2947–3017).

## Formalization notes

Line 1541 of `ShiWen-manuscript.tex` (`arXiv:2408.01913v1`) writes `‖l - l'‖ ≥ ζ₁ / 2` before
immediately applying `ζ̃₁^{-α₁ + α₀}` on line 1543, matching the intended `ζ̃_t / 2` on line 2413;
parameterizing Case B by a general inner separation `r_in ≥ 0` handles all scales uniformly.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_01913
open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

/-! ### 1. Universal Constants and Basic Helper Lemmas -/

section UniversalConstants

/-- Universal constant `2 * K(2, α₁ + α₀)` for Case A (`0`-good ball) row estimates. -/
def rowBoundConstA (α₁ α₀ : ℝ) : ℝ := 2 * tameConst 2 (α₁ + α₀)

theorem rowBoundConstA_def (α₁ α₀ : ℝ) :
    rowBoundConstA α₁ α₀ = 2 * tameConst 2 (α₁ + α₀) := by rfl

theorem rowBoundConstA_pos (α₁ α₀ : ℝ) : 0 < rowBoundConstA α₁ α₀ := by
  rw [rowBoundConstA_def]; exact mul_pos zero_lt_two (tameConst_pos (by omega) _)

/-- Universal constant `2 * K(2, α₁ + α₀)` for Case B (good resonant block) row estimates. -/
def rowBoundConstB (α₁ α₀ : ℝ) : ℝ := 2 * tameConst 2 (α₁ + α₀)

theorem rowBoundConstB_def (α₁ α₀ : ℝ) :
    rowBoundConstB α₁ α₀ = 2 * tameConst 2 (α₁ + α₀) := by rfl

theorem rowBoundConstB_pos (α₁ α₀ : ℝ) : 0 < rowBoundConstB α₁ α₀ := by
  rw [rowBoundConstB_def]; exact mul_pos zero_lt_two (tameConst_pos (by omega) _)

/-- Finite real Neumann-series factor `∑' i, (i + 1) * K(i + 1, α) / 2 ^ i` bounding
`sobolevNorm α ((R_B + K)⁻¹) ≤ 1 + neumannSeriesConst α * sobolevNorm α K`. -/
def neumannSeriesConst (α : ℝ) : ℝ :=
  (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)).toReal

theorem neumannSeriesConst_def (α : ℝ) :
    neumannSeriesConst α =
      (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)).toReal := by
  rfl

private lemma neumannSeriesENNReal_lt_top (α : ℝ) :
    (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)) < ⊤ := by
  have hle : (∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)) ≤
      ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i) :=
    tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal <| by
      have h1 : tameConst (i + 1) α ≤ tameConst (2 * (i + 1)) α := by
        rw [tameConst_mul]
        exact le_mul_of_one_le_left (tameConst_pos (Nat.succ_pos i) α).le
          (one_le_tameConst (by omega) α)
      gcongr
  refine lt_of_le_of_lt hle ?_
  have hp := pertConst_lt_top α
  rw [pertConst_def] at hp
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (tameConst 2 α) :=
    ENNReal.ofReal_pos.mpr (tameConst_pos (by omega) α)
  have hadd : (3 + ∑' i : ℕ,
      ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (2 * (i + 1)) α / 2 ^ i)) < ⊤ := by
    by_contra htop; push Not at htop; rw [top_le_iff] at htop
    rw [htop, ENNReal.mul_top hpos.ne'] at hp; exact lt_irrefl ⊤ hp
  exact lt_of_le_of_lt le_add_self hadd

theorem neumannSeriesConst_pos (α : ℝ) : 0 < neumannSeriesConst α := by
  rw [neumannSeriesConst_def]
  refine ENNReal.toReal_pos ?_ (neumannSeriesENNReal_lt_top α).ne
  have h0 : ENNReal.ofReal (1 * tameConst 1 α / 1) ≤
      ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i) := by
    simpa using le_tsum
      (fun i : ℕ ↦ ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i)) 0
  exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by simp [tameConst_pos])) h0).ne'

theorem ofReal_neumannSeriesConst (α : ℝ) :
    ENNReal.ofReal (neumannSeriesConst α) =
      ∑' i : ℕ, ENNReal.ofReal (((i + 1 : ℕ) : ℝ) * tameConst (i + 1) α / 2 ^ i) :=
  ENNReal.ofReal_toReal (neumannSeriesENNReal_lt_top α).ne

theorem neumannSeriesConst_mono {α' α : ℝ} (h : α' ≤ α) :
    neumannSeriesConst α' ≤ neumannSeriesConst α := by
  rw [neumannSeriesConst_def, neumannSeriesConst_def]
  refine ENNReal.toReal_mono (neumannSeriesENNReal_lt_top α).ne (tsum_le_tsum fun i ↦ ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have ht : tameConst (i + 1) α' ≤ tameConst (i + 1) α := by
    rw [tameConst_def, tameConst_def]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos i)
      (max_le_max_left 0 (by linarith))
  gcongr

/-- Universal constant `K(2, α₁) * (3 + neumannSeriesConst α₁)` for full-cover Green's function
Sobolev bounds (`greenOp_bounds_of_gluing_cover`). -/
def gluingCoverConst (α₁ : ℝ) : ℝ := tameConst 2 α₁ * (3 + neumannSeriesConst α₁)

theorem gluingCoverConst_def (α₁ : ℝ) :
    gluingCoverConst α₁ = tameConst 2 α₁ * (3 + neumannSeriesConst α₁) := by rfl

theorem gluingCoverConst_pos (α₁ : ℝ) : 0 < gluingCoverConst α₁ := by
  rw [gluingCoverConst_def]
  have h1 := tameConst_pos (n := 2) (by omega) α₁
  have h2 := neumannSeriesConst_pos α₁
  positivity

/-- Universal constant `6 * K(2, α₁)^2 * (1 + neumannSeriesConst α₁)` governing the perturbation
smallness hypothesis in constructive block-inverse estimates. -/
def constructiveSmallConst (α₁ : ℝ) : ℝ :=
  6 * tameConst 2 α₁ ^ 2 * (1 + neumannSeriesConst α₁)

theorem constructiveSmallConst_def (α₁ : ℝ) :
    constructiveSmallConst α₁ = 6 * tameConst 2 α₁ ^ 2 * (1 + neumannSeriesConst α₁) := by rfl

theorem constructiveSmallConst_pos (α₁ : ℝ) : 0 < constructiveSmallConst α₁ := by
  rw [constructiveSmallConst_def]
  have h1 := tameConst_pos (n := 2) (by omega) α₁
  have h2 := neumannSeriesConst_pos α₁
  positivity

/-- Universal constant `60 * 4^{max 0 α₁} * K(2, α₁)^4 * (1 + neumannSeriesConst α₁)^2` for
constructive block-inverse Sobolev bounds. -/
def constructiveBlockConst (α₁ : ℝ) : ℝ :=
  60 * (4 : ℝ) ^ max 0 α₁ * tameConst 2 α₁ ^ 4 * (1 + neumannSeriesConst α₁) ^ 2

theorem constructiveBlockConst_def (α₁ : ℝ) :
    constructiveBlockConst α₁ =
      60 * (4 : ℝ) ^ max 0 α₁ * tameConst 2 α₁ ^ 4 * (1 + neumannSeriesConst α₁) ^ 2 := by rfl

theorem constructiveBlockConst_pos (α₁ : ℝ) : 0 < constructiveBlockConst α₁ := by
  rw [constructiveBlockConst_def]
  have h1 := tameConst_pos (n := 2) (by omega) α₁
  have h2 := neumannSeriesConst_pos α₁
  positivity

/-- Monotonicity of `tameConst n α` in the Sobolev exponent `α` for `1 ≤ n`. -/
theorem tameConst_mono_right (n : ℕ) (hn : 1 ≤ n) {α' α : ℝ} (h : α' ≤ α) :
    tameConst n α' ≤ tameConst n α := by
  rw [tameConst_def, tameConst_def]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (max_le_max_left 0 (by linarith))

/-- Monotonicity of `pertConst α` in the Sobolev exponent `α`. -/
theorem pertConst_mono {α' α : ℝ} (h : α' ≤ α) : pertConst α' ≤ pertConst α := by
  rw [pertConst_def, pertConst_def]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (tameConst_mono_right 2 (by omega) h)) ?_
  refine add_le_add le_rfl (tsum_le_tsum fun i ↦ ENNReal.ofReal_le_ofReal ?_)
  have ht := tameConst_mono_right (2 * (i + 1)) (by omega) h
  gcongr

end UniversalConstants

/-! ### 2. Local-Patch `K` & `L` Row-Gluing Operators and Algebraic Identity -/

section LocalPatchGluing

variable {d : ℕ}

/-- Local off-patch hopping perturbation
`Q_l = ε • (greenOp U T ∘L restrictOp U ∘L hoppingOp φ ∘L restrictOp (X \ U))`. -/
def patchPerturbOp (X U : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d) :
    L2Op d :=
  ε • (greenOp (U : Set (Fin d → ℤ)) T ∘L restrictOp (U : Set (Fin d → ℤ)) ∘L
    hoppingOp φ ∘L restrictOp ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)))

theorem patchPerturbOp_def (X U : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d) :
    patchPerturbOp X U φ ε T =
      ε • (greenOp (U : Set (Fin d → ℤ)) T ∘L restrictOp (U : Set (Fin d → ℤ)) ∘L
        hoppingOp φ ∘L restrictOp ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) := by rfl

/-- `patchPerturbOp X U φ ε T` belongs to `InBlockOp U (X \ U)`. -/
theorem inBlockOp_patchPerturbOp (X U : Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ)
    (T : L2Op d) :
    InBlockOp (U : Set (Fin d → ℤ)) ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
      (patchPerturbOp X U φ ε T) := by
  rw [inBlockOp_iff, patchPerturbOp_def, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]
  congr 1
  have hG := greenOp_inBlockOp (U : Set (Fin d → ℤ)) T
  calc restrictOp (U : Set (Fin d → ℤ)) ∘L (greenOp (U : Set (Fin d → ℤ)) T ∘L
        restrictOp (U : Set (Fin d → ℤ)) ∘L hoppingOp φ ∘L
        restrictOp ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) ∘L
        restrictOp ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
      = (restrictOp (U : Set (Fin d → ℤ)) ∘L greenOp (U : Set (Fin d → ℤ)) T) ∘L
        restrictOp (U : Set (Fin d → ℤ)) ∘L hoppingOp φ ∘L
        (restrictOp ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) ∘L
          restrictOp ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) := by
        simp only [ContinuousLinearMap.comp_assoc]
    _ = _ := by rw [inBlockOp_comp_restrictOp_left hG, restrictOp_comp_self]

private lemma finite_block_kernel_lt_top (G X : Finset (Fin d → ℤ))
    (A : (Fin d → ℤ) → (Fin d → ℤ) → ℂ)
    (hsupp : ∀ m n, (m ∉ G ∨ n ∉ X) → A m n = 0) :
    (∑' k : Fin d → ℤ, ⨆ l : Fin d → ℤ, (‖A (k + l) l‖₊ : ℝ≥0∞)) < ⊤ := by
  rw [tsum_eq_sum (s := diffFinset G X)]
  · refine ENNReal.sum_lt_top.mpr fun k _ ↦ ?_
    let C : NNReal := X.sup fun l ↦ ‖A (k + l) l‖₊
    refine lt_of_le_of_lt (iSup_le (a := (C : ℝ≥0∞)) fun l ↦ ?_) ENNReal.coe_lt_top
    by_cases hl : l ∈ X
    · exact ENNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j ↦ ‖A (k + j) j‖₊) hl)
    · simp [hsupp (k + l) l (Or.inr hl)]
  · intro k hk
    refine le_antisymm (iSup_le fun l ↦ ?_) zero_le
    by_cases h1 : k + l ∈ G
    · by_cases h2 : l ∈ X
      · exact False.elim (hk (mem_diffFinset.mpr ⟨k + l, h1, l, h2, by abel⟩))
      · simp [hsupp (k + l) l (Or.inr h2)]
    · simp [hsupp (k + l) l (Or.inl h1)]

/-- Row-glued local Green's operator `L ∈ M_X^G` with entries
`L(l, l') = (T_{U l})⁻¹(l, l')` for `l ∈ G`, `l' ∈ U l`, and `0` otherwise. -/
def gluingLOp (G : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ)) (T : L2Op d) :
    L2Op d :=
  ofKernel fun l l' ↦
    if l ∈ G ∧ l' ∈ U l then opEntry (greenOp (U l : Set (Fin d → ℤ)) T) l l' else 0

theorem gluingLOp_def (G : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (T : L2Op d) :
    gluingLOp G U T =
      ofKernel fun l l' ↦
        if l ∈ G ∧ l' ∈ U l then opEntry (greenOp (U l : Set (Fin d → ℤ)) T) l l' else 0 := by rfl

/-- Row-glued boundary hopping operator `K ∈ M_X^G` with entries
`K(l, l') = Q_l(l, l')` for `l ∈ G`, `l' ∈ X \ U l`, and `0` otherwise. -/
def gluingKOp (G X : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d) : L2Op d :=
  ofKernel fun l l' ↦
    if l ∈ G ∧ l' ∈ X \ U l then opEntry (patchPerturbOp X (U l) φ ε T) l l' else 0

theorem gluingKOp_def (G X : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d) :
    gluingKOp G X U φ ε T =
      ofKernel fun l l' ↦
        if l ∈ G ∧ l' ∈ X \ U l then opEntry (patchPerturbOp X (U l) φ ε T) l l' else 0 := by rfl

@[simp, grind =] theorem opEntry_gluingLOp (G : Finset (Fin d → ℤ))
    (U : (Fin d → ℤ) → Finset (Fin d → ℤ)) (T : L2Op d) (l l' : Fin d → ℤ) :
    opEntry (gluingLOp G U T) l l' =
      if l ∈ G ∧ l' ∈ U l then opEntry (greenOp (U l : Set (Fin d → ℤ)) T) l l' else 0 := by
  classical
  rw [gluingLOp_def]
  refine opEntry_ofKernel (finite_block_kernel_lt_top G (G.biUnion U) _ fun m n hmn ↦ ?_) l l'
  rcases hmn with hm | hn
  · simp [hm]
  · split_ifs with h
    · exact False.elim (hn (Finset.mem_biUnion.mpr ⟨m, h.1, h.2⟩))
    · rfl

@[simp, grind =] theorem opEntry_gluingKOp (G X : Finset (Fin d → ℤ))
    (U : (Fin d → ℤ) → Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d)
    (l l' : Fin d → ℤ) :
    opEntry (gluingKOp G X U φ ε T) l l' =
      if l ∈ G ∧ l' ∈ X \ U l then opEntry (patchPerturbOp X (U l) φ ε T) l l' else 0 := by
  rw [gluingKOp_def]
  refine opEntry_ofKernel (finite_block_kernel_lt_top G X _ fun m n hmn ↦ ?_) l l'
  rcases hmn with hm | hn
  · simp [hm]
  · split_ifs with h
    · exact False.elim (hn (Finset.sdiff_subset h.2))
    · rfl

/-- `gluingLOp G U T` lies in `InBlockOp G X` whenever `U l ⊆ X` for all `l ∈ G`. -/
theorem inBlockOp_gluingLOp {G X : Finset (Fin d → ℤ)} {U : (Fin d → ℤ) → Finset (Fin d → ℤ)}
    (hUX : ∀ l ∈ G, U l ⊆ X) (T : L2Op d) :
    InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) (gluingLOp G U T) := by
  rw [inBlockOp_iff_opEntry]; intro m n hmn
  rw [opEntry_gluingLOp]
  rcases hmn with hm | hn
  · have hm' : m ∉ G := fun h ↦ hm (Finset.mem_coe.mpr h)
    simp [hm']
  · split_ifs with h
    · exact False.elim (hn (Finset.mem_coe.mpr (hUX m h.1 h.2)))
    · rfl

/-- `gluingKOp G X U φ ε T` lies in `InBlockOp G X`. -/
theorem inBlockOp_gluingKOp (G X : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ))
    (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d) :
    InBlockOp (G : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) (gluingKOp G X U φ ε T) := by
  rw [inBlockOp_iff_opEntry]; intro m n hmn
  rw [opEntry_gluingKOp]
  rcases hmn with hm | hn
  · have hm' : m ∉ G := fun h ↦ hm (Finset.mem_coe.mpr h)
    simp [hm']
  · split_ifs with h
    · exact False.elim (hn (Finset.mem_coe.mpr (Finset.sdiff_subset h.2)))
    · rfl

/-- Row identity for `gluingLOp`: for `l ∈ G`, row `l` of `gluingLOp G U T` coincides with row `l`
of `greenOp (U l) T`. -/
theorem rowRestrict_gluingLOp_eq (G : Finset (Fin d → ℤ)) (U : (Fin d → ℤ) → Finset (Fin d → ℤ))
    {l : Fin d → ℤ} (hl : l ∈ G) (T : L2Op d) :
    rowRestrict (gluingLOp G U T) l = rowRestrict (greenOp (U l : Set (Fin d → ℤ)) T) l := by
  refine ext_opEntry fun m n ↦ ?_
  rw [opEntry_rowRestrict, opEntry_rowRestrict]
  by_cases hml : m = l
  · subst hml; simp only [↓reduceIte, opEntry_gluingLOp, hl, true_and]
    by_cases hn : n ∈ U m
    · simp [hn]
    · simp [hn, inBlockOp_iff_opEntry.mp (greenOp_inBlockOp (U m : Set (Fin d → ℤ)) T) m n
        (Or.inr (Finset.mem_coe.mp.mt hn))]
  · simp [hml]

/-- Row identity for `gluingKOp`: for `l ∈ G`, row `l` of `gluingKOp G X U φ ε T` coincides with
row `l` of `patchPerturbOp X (U l) φ ε T`. -/
theorem rowRestrict_gluingKOp_eq (G X : Finset (Fin d → ℤ))
    (U : (Fin d → ℤ) → Finset (Fin d → ℤ)) (φ : (Fin d → ℤ) → ℂ) (ε : ℂ) (T : L2Op d)
    {l : Fin d → ℤ} (hl : l ∈ G) :
    rowRestrict (gluingKOp G X U φ ε T) l = rowRestrict (patchPerturbOp X (U l) φ ε T) l := by
  refine ext_opEntry fun m n ↦ ?_
  rw [opEntry_rowRestrict, opEntry_rowRestrict]
  by_cases hml : m = l
  · subst hml; simp only [↓reduceIte, opEntry_gluingKOp, hl, true_and]
    by_cases hn : n ∈ X \ U m
    · simp [hn]
    · have hblk := inBlockOp_patchPerturbOp X (U m) φ ε T
      simp [hn, inBlockOp_iff_opEntry.mp hblk m n (Or.inr (Finset.mem_coe.mp.mt hn))]
  · simp [hml]

/-- Exact algebraic row-gluing identity: for `T = shiftedOp v ω φ ε θ E` and local invertible
patches `U l ⊆ X` (`l ∈ U l`), `gluingLOp G U T ∘L restrictSub T X = restrictOp G + gluingKOp`. -/
theorem gluing_L_comp_T_eq {G X : Finset (Fin d → ℤ)} {U : (Fin d → ℤ) → Finset (Fin d → ℤ)}
    (hGX : G ⊆ X) (hlU : ∀ l ∈ G, l ∈ U l) (hUX : ∀ l ∈ G, U l ⊆ X)
    {v : ℂ → ℂ} {ω : Fin d → ℝ} {φ : (Fin d → ℤ) → ℂ} {ε θ E : ℂ}
    (hv : BddAbove (Set.range fun n : Fin d → ℤ ↦ ‖v (θ + (dotOmega n ω : ℂ))‖))
    (hinv : ∀ l ∈ G, IsInvertibleOn (U l : Set (Fin d → ℤ)) (shiftedOp v ω φ ε θ E)) :
    let T := shiftedOp v ω φ ε θ E
    gluingLOp G U T ∘L restrictSub T (X : Set (Fin d → ℤ)) =
      restrictOp (G : Set (Fin d → ℤ)) + gluingKOp G X U φ ε T := by
  intro T
  have hT_eq : T = ε • hoppingOp φ + diagOp fun n ↦ v (θ + (dotOmega n ω : ℂ)) - E :=
    shiftedOp_eq_smul_hoppingOp_add_diagOp v ω φ ε θ E hv
  have hfbdd := bddAbove_potential_sub_const E hv
  refine ext_opEntry fun l l' ↦ ?_
  by_cases hl : l ∈ G
  · have hrowL := rowRestrict_gluingLOp_eq G U hl T
    have hLHS : opEntry (gluingLOp G U T ∘L restrictSub T (X : Set (Fin d → ℤ))) l l' =
        opEntry (greenOp (U l : Set (Fin d → ℤ)) T ∘L
          restrictSub T (X : Set (Fin d → ℤ))) l l' := by
      have h1 : opEntry (rowRestrict (gluingLOp G U T) l ∘L restrictSub T (X : Set (Fin d → ℤ)))
          l l' = opEntry (rowRestrict (greenOp (U l : Set (Fin d → ℤ)) T) l ∘L
            restrictSub T (X : Set (Fin d → ℤ))) l l' := by rw [hrowL]
      simpa only [rowRestrict_def, ContinuousLinearMap.comp_assoc, opEntry_restrictOp_comp,
        Set.mem_singleton_iff, Set.indicator_of_mem] using h1
    rw [hLHS, opEntry_add, opEntry_restrictOp, Set.indicator_of_mem (Finset.mem_coe.mpr hl),
      opEntry_gluingKOp]
    have hUX_set : (U l : Set (Fin d → ℤ)) ⊆ (X : Set (Fin d → ℤ)) :=
      Finset.coe_subset.mpr (hUX l hl)
    have hRX_split : restrictOp (X : Set (Fin d → ℤ)) =
        restrictOp (U l : Set (Fin d → ℤ)) +
          restrictOp ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) := by
      rw [Finset.coe_sdiff, ← restrictOp_union_of_disjoint disjoint_sdiff_self_right,
        Set.union_sdiff_cancel hUX_set]
    have hGU_blk := greenOp_inBlockOp (U l : Set (Fin d → ℤ)) T
    have hGU_RX : greenOp (U l : Set (Fin d → ℤ)) T ∘L restrictOp (X : Set (Fin d → ℤ)) =
        greenOp (U l : Set (Fin d → ℤ)) T ∘L restrictOp (U l : Set (Fin d → ℤ)) := by
      conv_lhs => rw [← inBlockOp_comp_restrictOp_right hGU_blk]
      rw [ContinuousLinearMap.comp_assoc, restrictOp_comp_of_subset hUX_set]
    have hdiag_vanish : restrictOp (U l : Set (Fin d → ℤ)) ∘L
        diagOp (fun n ↦ v (θ + (dotOmega n ω : ℂ)) - E) ∘L
        restrictOp ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) = 0 := by
      refine ext_opEntry fun m n ↦ ?_
      rw [opEntry_restrictOp_comp]
      by_cases hm : m ∈ (U l : Set (Fin d → ℤ))
      · rw [Set.indicator_of_mem hm, opEntry_comp_restrictOp]
        by_cases hn : n ∈ ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
        · rw [Set.indicator_of_mem hn, opEntry_diagOp hfbdd]
          have hne : m ≠ n := fun h ↦ by
            subst h; exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hn)).2 (Finset.mem_coe.mp hm)
          simp [hne]
        · rw [Set.indicator_of_notMem hn, opEntry_zero]
      · rw [Set.indicator_of_notMem hm, opEntry_zero]
    have hcomp_eq : greenOp (U l : Set (Fin d → ℤ)) T ∘L restrictSub T (X : Set (Fin d → ℤ)) =
        restrictOp (U l : Set (Fin d → ℤ)) + patchPerturbOp X (U l) φ ε T := by
      calc greenOp (U l : Set (Fin d → ℤ)) T ∘L restrictSub T (X : Set (Fin d → ℤ))
          = (greenOp (U l : Set (Fin d → ℤ)) T ∘L restrictOp (X : Set (Fin d → ℤ))) ∘L T ∘L
              restrictOp (X : Set (Fin d → ℤ)) := by
            simp only [restrictSub_def, ContinuousLinearMap.comp_assoc]
        _ = greenOp (U l : Set (Fin d → ℤ)) T ∘L restrictOp (U l : Set (Fin d → ℤ)) ∘L T ∘L
              (restrictOp (U l : Set (Fin d → ℤ)) +
                restrictOp ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) := by
            rw [hGU_RX, hRX_split]; simp only [ContinuousLinearMap.comp_assoc]
        _ = (greenOp (U l : Set (Fin d → ℤ)) T ∘L restrictSub T (U l : Set (Fin d → ℤ))) +
              greenOp (U l : Set (Fin d → ℤ)) T ∘L
                (restrictOp (U l : Set (Fin d → ℤ)) ∘L T ∘L
                  restrictOp ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) := by
            simp only [restrictSub_def, ContinuousLinearMap.comp_add]
        _ = restrictOp (U l : Set (Fin d → ℤ)) + patchPerturbOp X (U l) φ ε T := by
            rw [greenOp_comp_restrictSub (hinv l hl)]; congr 1
            have hmid : restrictOp (U l : Set (Fin d → ℤ)) ∘L T ∘L
                restrictOp ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)) =
                ε • (restrictOp (U l : Set (Fin d → ℤ)) ∘L hoppingOp φ ∘L
                  restrictOp ((X \ U l : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))) := by
              rw [hT_eq, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hdiag_vanish,
                add_zero, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
            rw [hmid, ContinuousLinearMap.comp_smul, patchPerturbOp_def]
    rw [hcomp_eq, opEntry_add, opEntry_restrictOp]
    by_cases hl'U : l' ∈ U l
    · have hl'not : ¬ (l ∈ G ∧ l' ∈ X \ U l) := fun h ↦ (Finset.mem_sdiff.mp h.2).2 hl'U
      simp only [hl'not, ↓reduceIte, add_zero]
      by_cases hll' : l = l'
      · subst hll'
        have hP0 := inBlockOp_iff_opEntry.mp (inBlockOp_patchPerturbOp X (U l) φ ε T) l l
          (Or.inr (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp h)).2 hl'U))
        simp [Finset.mem_coe.mpr hl'U, hP0]
      · have hP0 := inBlockOp_iff_opEntry.mp (inBlockOp_patchPerturbOp X (U l) φ ε T) l l'
          (Or.inr (fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_coe.mp h)).2 hl'U))
        simp [Finset.mem_coe.mpr (hlU l hl), hll', hP0]
    · by_cases hl'X : l' ∈ X
      · have hl'diff : l' ∈ X \ U l := Finset.mem_sdiff.mpr ⟨hl'X, hl'U⟩
        have hne : l ≠ l' := fun h ↦ hl'U (h ▸ hlU l hl)
        simp [hl, hl'diff, Finset.mem_coe.mpr (hlU l hl), hne]
      · have hl'diff_not : l' ∉ X \ U l := fun h ↦ hl'X (Finset.sdiff_subset h)
        have hne : l ≠ l' := fun h ↦ hl'X (h ▸ hGX hl)
        have hP0 := inBlockOp_iff_opEntry.mp (inBlockOp_patchPerturbOp X (U l) φ ε T) l l'
          (Or.inr (fun h ↦ hl'X (Finset.sdiff_subset (Finset.mem_coe.mp h))))
        simp [hl'diff_not, Finset.mem_coe.mpr (hlU l hl), hne, hP0]
  · have hL_blk := inBlockOp_gluingLOp hUX T
    have hcomp_blk := inBlockOp_comp hL_blk (inBlockOp_restrictSub T (X : Set (Fin d → ℤ)))
    rw [inBlockOp_iff_opEntry.mp hcomp_blk l l' (Or.inl (Finset.mem_coe.mp.mt hl)),
      opEntry_add, opEntry_restrictOp, Set.indicator_of_notMem (Finset.mem_coe.mp.mt hl),
      opEntry_gluingKOp]
    simp [hl]

end LocalPatchGluing

/-! ### 3. Row-by-Row and Full-Cover Gluing Sobolev Estimates -/

section GluingRowAndCoverBounds

variable {d : ℕ}

private lemma sobolevNorm_patchPerturbOp_le {X U : Finset (Fin d → ℤ)} {φ : (Fin d → ℤ) → ℂ}
    {ε : ℂ} {T : L2Op d} {β β_max W_norm : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ β_max)
    (hW : sobolevNorm β_max (hoppingOp φ) ≤ ENNReal.ofReal W_norm) :
    sobolevNorm β (patchPerturbOp X U φ ε T) ≤
      ENNReal.ofReal (tameConst 2 β_max * ‖ε‖ * W_norm) *
        (sobolevNorm β (greenOp (U : Set (Fin d → ℤ)) T) +
          sobolevNorm 0 (greenOp (U : Set (Fin d → ℤ)) T)) := by
  let W_sub : L2Op d := restrictOp (U : Set (Fin d → ℤ)) ∘L hoppingOp φ ∘L
    restrictOp ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
  have hW_sub (γ : ℝ) (hγ : γ ≤ β_max) : sobolevNorm γ W_sub ≤ ENNReal.ofReal W_norm := by
    have hentry (m n : Fin d → ℤ) : ‖opEntry W_sub m n‖₊ ≤ ‖opEntry (hoppingOp φ) m n‖₊ := by
      dsimp only [W_sub]; rw [opEntry_restrictOp_comp]
      by_cases hm : m ∈ (U : Set (Fin d → ℤ))
      · rw [Set.indicator_of_mem hm, opEntry_comp_restrictOp]
        by_cases hn : n ∈ ((X \ U : Finset (Fin d → ℤ)) : Set (Fin d → ℤ))
        · rw [Set.indicator_of_mem hn]
        · rw [Set.indicator_of_notMem hn]; simp
      · simp [hm]
    have hle : sobolevNorm γ W_sub ≤ sobolevNorm γ (hoppingOp φ) := by
      rw [sobolevNorm_def, sobolevNorm_def]
      refine tsum_le_tsum fun k ↦ mul_le_mul' (iSup_le fun l ↦ ?_) le_rfl
      exact (ENNReal.coe_le_coe.mpr (hentry (k + l) l)).trans
        (le_iSup (fun j ↦ (‖opEntry (hoppingOp φ) (k + j) j‖₊ : ℝ≥0∞)) l)
    exact hle.trans ((sobolevNorm_mono hγ (hoppingOp φ)).trans hW)
  have htame := tameConst_mono_right 2 (by omega) hβ
  have heq : patchPerturbOp X U φ ε T = ε • (greenOp (U : Set (Fin d → ℤ)) T ∘L W_sub) := rfl
  rw [heq, sobolevNorm_smul]
  calc (‖ε‖₊ : ℝ≥0∞) * sobolevNorm β (greenOp (U : Set (Fin d → ℤ)) T ∘L W_sub)
      ≤ ENNReal.ofReal ‖ε‖ * (ENNReal.ofReal (tameConst 2 β) *
          (sobolevNorm 0 W_sub * sobolevNorm β (greenOp (U : Set (Fin d → ℤ)) T) +
            sobolevNorm 0 (greenOp (U : Set (Fin d → ℤ)) T) * sobolevNorm β W_sub)) := by
        rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
        exact mul_le_mul' le_rfl (sobolevNorm_comp_le hβ0 _ _)
    _ ≤ ENNReal.ofReal ‖ε‖ * (ENNReal.ofReal (tameConst 2 β_max) *
          (ENNReal.ofReal W_norm * sobolevNorm β (greenOp (U : Set (Fin d → ℤ)) T) +
            sobolevNorm 0 (greenOp (U : Set (Fin d → ℤ)) T) * ENNReal.ofReal W_norm)) := by
        gcongr
        · exact hW_sub 0 (hβ0.trans hβ)
        · exact hW_sub β hβ
    _ = ENNReal.ofReal (tameConst 2 β_max * ‖ε‖ * W_norm) *
          (sobolevNorm β (greenOp (U : Set (Fin d → ℤ)) T) +
            sobolevNorm 0 (greenOp (U : Set (Fin d → ℤ)) T)) := by
        have ht_nn := (tameConst_pos (n := 2) (by omega) β_max).le
        rw [ENNReal.ofReal_mul (mul_nonneg ht_nn (norm_nonneg ε)), ENNReal.ofReal_mul ht_nn]
        ring

/-- Case A (`0`-good ball patch) row-by-row Sobolev norm estimates: if
`sobolevNorm (α₁ + α₀) (greenOp (U l) T) ≤ B_0` and `∀ l' ∈ X \ U l, r_0 ≤ ‖l - l'‖` (`r_0 ≥ 0`),
then row `l` of `K` and `L` satisfies the stated `α₀`- and `(α + α₀)`-Sobolev bounds. -/
theorem gluing_row_bounds_zeroGood {G X : Finset (Fin d → ℤ)}
    {U : (Fin d → ℤ) → Finset (Fin d → ℤ)} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {T : L2Op d}
    {α₁ α₀ W_norm B_0 r_0 : ℝ} (hα₀ : 0 < α₀) (hα₁ : α₀ < α₁) (hW0 : 0 ≤ W_norm)
    (hB0 : 0 ≤ B_0) (hr0 : 0 ≤ r_0)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {l : Fin d → ℤ} (hl : l ∈ G)
    (hgreen : sobolevNorm (α₁ + α₀) (greenOp (U l : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal B_0)
    (hdist : ∀ l' ∈ X \ U l, r_0 ≤ ‖l - l'‖) :
    sobolevNorm α₀ (rowRestrict (gluingKOp G X U φ ε T) l) ≤
      ENNReal.ofReal (rowBoundConstA α₁ α₀ * ‖ε‖ * W_norm * B_0 * (1 + r_0) ^ (-α₁ + α₀)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) α₁,
      sobolevNorm (α + α₀) (rowRestrict (gluingKOp G X U φ ε T) l) ≤
        ENNReal.ofReal (rowBoundConstA α₁ α₀ * ‖ε‖ * W_norm * B_0)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) α₁,
      sobolevNorm (α + α₀) (rowRestrict (gluingLOp G U T) l) ≤ ENNReal.ofReal B_0) := by
  have hQ_bound (β : ℝ) (hβ0 : 0 ≤ β) (hβ : β ≤ α₁ + α₀) :
      sobolevNorm β (patchPerturbOp X (U l) φ ε T) ≤
        ENNReal.ofReal (rowBoundConstA α₁ α₀ * ‖ε‖ * W_norm * B_0) := by
    calc sobolevNorm β (patchPerturbOp X (U l) φ ε T)
        ≤ ENNReal.ofReal (tameConst 2 (α₁ + α₀) * ‖ε‖ * W_norm) *
            (sobolevNorm β (greenOp (U l : Set (Fin d → ℤ)) T) +
              sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T)) :=
          sobolevNorm_patchPerturbOp_le hβ0 hβ hW
      _ ≤ ENNReal.ofReal (tameConst 2 (α₁ + α₀) * ‖ε‖ * W_norm) *
            (ENNReal.ofReal B_0 + ENNReal.ofReal B_0) := by
          gcongr
          · exact (sobolevNorm_mono hβ _).trans hgreen
          · exact (sobolevNorm_mono (hβ0.trans hβ) _).trans hgreen
      _ = ENNReal.ofReal (rowBoundConstA α₁ α₀ * ‖ε‖ * W_norm * B_0) := by
          have ht := (tameConst_pos (n := 2) (by omega) (α₁ + α₀)).le
          rw [← ENNReal.ofReal_add hB0 hB0,
            ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ht (norm_nonneg ε)) hW0),
            rowBoundConstA_def]
          congr 1; ring
  refine ⟨?_, fun α hα ↦ ?_, fun α hα ↦ ?_⟩
  · have hvan : ∀ m n, ‖m - n‖ < r_0 →
        opEntry (rowRestrict (gluingKOp G X U φ ε T) l) m n = 0 := by
      intro m n hmn; rw [opEntry_rowRestrict]
      by_cases hml : m = l
      · subst hml; simp only [↓reduceIte, opEntry_gluingKOp]
        split_ifs with h
        · exact absurd hmn (not_lt.mpr (hdist n h.2))
        · rfl
      · simp [hml]
    calc sobolevNorm α₀ (rowRestrict (gluingKOp G X U φ ε T) l)
        ≤ ENNReal.ofReal ((1 + r_0) ^ (-(α₁ - α₀))) *
            sobolevNorm α₁ (rowRestrict (gluingKOp G X U φ ε T) l) :=
          sobolevNorm_le_of_vanish_lt hα₁.le hr0 hvan
      _ ≤ ENNReal.ofReal ((1 + r_0) ^ (-(α₁ - α₀))) *
            sobolevNorm α₁ (patchPerturbOp X (U l) φ ε T) := by
          rw [rowRestrict_gluingKOp_eq G X U φ ε T hl]
          gcongr; exact sobolevNorm_rowRestrict_le α₁ _ l
      _ ≤ ENNReal.ofReal ((1 + r_0) ^ (-(α₁ - α₀))) *
            ENNReal.ofReal (rowBoundConstA α₁ α₀ * ‖ε‖ * W_norm * B_0) :=
          mul_le_mul' le_rfl (hQ_bound α₁ (by linarith) (by linarith))
      _ = ENNReal.ofReal (rowBoundConstA α₁ α₀ * ‖ε‖ * W_norm * B_0 *
            (1 + r_0) ^ (-α₁ + α₀)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]; congr 1
          rw [show -(α₁ - α₀) = -α₁ + α₀ by ring]; ring
  · rw [rowRestrict_gluingKOp_eq G X U φ ε T hl]
    exact (sobolevNorm_rowRestrict_le (α + α₀) _ l).trans
      (hQ_bound (α + α₀) (by linarith [hα.1]) (by linarith [hα.2]))
  · rw [rowRestrict_gluingLOp_eq G U hl T]
    exact (sobolevNorm_rowRestrict_le (α + α₀) _ l).trans
      ((sobolevNorm_mono (by linarith [hα.2] : α + α₀ ≤ α₁ + α₀) _).trans hgreen)

/-- Case B (good resonant block patch) row-by-row Sobolev norm estimates: if `U l` has diameter
`≤ D_tilde`, inner separation `r_in ≤ ‖l - l'‖` (`l' ∈ X \ U l`), and `greenOp (U l) T` satisfies
`0`-norm bound `B_zero` and `α`-norm bound `ζ ^ α * B_pos` for `α ∈ (0, α₁]`, then row `l` of `K`
and `L` satisfies the stated `α₀`- and `(α + α₀)`-Sobolev bounds. -/
theorem gluing_row_bounds_block {G X : Finset (Fin d → ℤ)}
    {U : (Fin d → ℤ) → Finset (Fin d → ℤ)} {φ : (Fin d → ℤ) → ℂ} {ε : ℂ} {T : L2Op d}
    {α₁ α₀ W_norm ζ D_tilde r_in B_zero B_pos : ℝ}
    (hα₀ : 0 < α₀) (hα₁ : α₀ < α₁) (hε : ‖ε‖ ≤ 1) (hW0 : 0 ≤ W_norm)
    (hζ : 1 ≤ ζ) (hD : 0 ≤ D_tilde) (hr : 0 ≤ r_in) (hBz : 0 ≤ B_zero) (hBp : 0 ≤ B_pos)
    (hW : sobolevNorm (α₁ + α₀) (hoppingOp φ) ≤ ENNReal.ofReal W_norm)
    {l : Fin d → ℤ} (hl : l ∈ G)
    (hdiam : ∀ x ∈ U l, ∀ y ∈ U l, ‖x - y‖ ≤ D_tilde)
    (hdist : ∀ l' ∈ X \ U l, r_in ≤ ‖l - l'‖)
    (hg0 : sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal B_zero)
    (hgα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm α (greenOp (U l : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal (ζ ^ α * B_pos)) :
    sobolevNorm α₀ (rowRestrict (gluingKOp G X U φ ε T) l) ≤
      ENNReal.ofReal (rowBoundConstB α₁ α₀ * W_norm * ζ ^ α₁ * (1 + r_in) ^ (-α₁ + α₀) * B_pos) ∧
    (∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm (α + α₀) (rowRestrict (gluingKOp G X U φ ε T) l) ≤
        ENNReal.ofReal (rowBoundConstB α₁ α₀ * W_norm * ζ ^ α * (1 + D_tilde) ^ α₀ *
          (B_pos + B_zero))) ∧
    sobolevNorm α₀ (rowRestrict (gluingLOp G U T) l) ≤
      ENNReal.ofReal ((1 + D_tilde) ^ α₀ * B_zero) ∧
    (∀ α ∈ Set.Ioc (0 : ℝ) α₁,
      sobolevNorm (α + α₀) (rowRestrict (gluingLOp G U T) l) ≤
        ENNReal.ofReal ((1 + D_tilde) ^ α₀ * ζ ^ α * B_pos)) := by
  have hG_van : ∀ m n, D_tilde < ‖m - n‖ → opEntry (greenOp (U l : Set (Fin d → ℤ)) T) m n = 0 := by
    intro m n hmn
    by_cases hm : m ∈ U l
    · by_cases hn : n ∈ U l
      · exact absurd hmn (not_lt.mpr (hdiam m hm n hn))
      · exact inBlockOp_iff_opEntry.mp (greenOp_inBlockOp (U l : Set (Fin d → ℤ)) T) m n
          (Or.inr (Finset.mem_coe.mp.mt hn))
    · exact inBlockOp_iff_opEntry.mp (greenOp_inBlockOp (U l : Set (Fin d → ℤ)) T) m n
        (Or.inl (Finset.mem_coe.mp.mt hm))
  have hG_smooth (β : ℝ) : sobolevNorm (β + α₀) (greenOp (U l : Set (Fin d → ℤ)) T) ≤
      ENNReal.ofReal ((1 + D_tilde) ^ α₀) * sobolevNorm β (greenOp (U l : Set (Fin d → ℤ)) T) := by
    simpa only [add_sub_cancel_left] using
      sobolevNorm_le_of_vanish_gt (α' := β) (α := β + α₀) (by linarith) hD hG_van
  have ht_pos := tameConst_pos (n := 2) (by omega) (α₁ + α₀)
  have hεW : tameConst 2 (α₁ + α₀) * ‖ε‖ * W_norm ≤ tameConst 2 (α₁ + α₀) * W_norm :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right ht_pos.le hε) hW0
  refine ⟨?_, fun α hα ↦ ?_, ?_, fun α hα ↦ ?_⟩
  · have hQ1 : sobolevNorm α₁ (patchPerturbOp X (U l) φ ε T) ≤
        ENNReal.ofReal (rowBoundConstB α₁ α₀ * W_norm * ζ ^ α₁ * B_pos) := by
      have hg0_le_α1 : sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T) ≤
          ENNReal.ofReal (ζ ^ α₁ * B_pos) :=
        (sobolevNorm_mono (by linarith : (0 : ℝ) ≤ α₁) _).trans (hgα α₁ ⟨by linarith, le_rfl⟩)
      calc sobolevNorm α₁ (patchPerturbOp X (U l) φ ε T)
          ≤ ENNReal.ofReal (tameConst 2 (α₁ + α₀) * ‖ε‖ * W_norm) *
              (sobolevNorm α₁ (greenOp (U l : Set (Fin d → ℤ)) T) +
                sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T)) :=
            sobolevNorm_patchPerturbOp_le (by linarith) (by linarith) hW
        _ ≤ ENNReal.ofReal (tameConst 2 (α₁ + α₀) * W_norm) *
              (ENNReal.ofReal (ζ ^ α₁ * B_pos) + ENNReal.ofReal (ζ ^ α₁ * B_pos)) := by
            gcongr
            · exact hgα α₁ ⟨by linarith, le_rfl⟩
        _ = ENNReal.ofReal (rowBoundConstB α₁ α₀ * W_norm * ζ ^ α₁ * B_pos) := by
            have hzp : 0 ≤ ζ ^ α₁ * B_pos := mul_nonneg (Real.rpow_nonneg (by linarith) _) hBp
            rw [← ENNReal.ofReal_add hzp hzp,
              ← ENNReal.ofReal_mul (mul_nonneg ht_pos.le hW0), rowBoundConstB_def]
            congr 1; ring
    have hvan : ∀ m n, ‖m - n‖ < r_in →
        opEntry (rowRestrict (gluingKOp G X U φ ε T) l) m n = 0 := by
      intro m n hmn; rw [opEntry_rowRestrict]
      by_cases hml : m = l
      · subst hml; simp only [↓reduceIte, opEntry_gluingKOp]
        split_ifs with h
        · exact absurd hmn (not_lt.mpr (hdist n h.2))
        · rfl
      · simp [hml]
    calc sobolevNorm α₀ (rowRestrict (gluingKOp G X U φ ε T) l)
        ≤ ENNReal.ofReal ((1 + r_in) ^ (-(α₁ - α₀))) *
            sobolevNorm α₁ (rowRestrict (gluingKOp G X U φ ε T) l) :=
          sobolevNorm_le_of_vanish_lt hα₁.le hr hvan
      _ ≤ ENNReal.ofReal ((1 + r_in) ^ (-(α₁ - α₀))) *
            sobolevNorm α₁ (patchPerturbOp X (U l) φ ε T) := by
          rw [rowRestrict_gluingKOp_eq G X U φ ε T hl]
          gcongr; exact sobolevNorm_rowRestrict_le α₁ _ l
      _ ≤ ENNReal.ofReal ((1 + r_in) ^ (-(α₁ - α₀))) *
            ENNReal.ofReal (rowBoundConstB α₁ α₀ * W_norm * ζ ^ α₁ * B_pos) :=
          mul_le_mul' le_rfl hQ1
      _ = ENNReal.ofReal (rowBoundConstB α₁ α₀ * W_norm * ζ ^ α₁ *
            (1 + r_in) ^ (-α₁ + α₀) * B_pos) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)]; congr 1
          rw [show -(α₁ - α₀) = -α₁ + α₀ by ring]; ring
  · rw [rowRestrict_gluingKOp_eq G X U φ ε T hl]
    have h1D : 1 ≤ (1 + D_tilde) ^ α₀ := Real.one_le_rpow (by linarith) hα₀.le
    have hζα : 1 ≤ ζ ^ α := Real.one_le_rpow hζ hα.1.le
    have hGα0 : sobolevNorm (α + α₀) (greenOp (U l : Set (Fin d → ℤ)) T) ≤
        ENNReal.ofReal (ζ ^ α * (1 + D_tilde) ^ α₀ * B_pos) := by
      calc sobolevNorm (α + α₀) (greenOp (U l : Set (Fin d → ℤ)) T)
          ≤ ENNReal.ofReal ((1 + D_tilde) ^ α₀) *
              sobolevNorm α (greenOp (U l : Set (Fin d → ℤ)) T) := hG_smooth α
        _ ≤ ENNReal.ofReal ((1 + D_tilde) ^ α₀) * ENNReal.ofReal (ζ ^ α * B_pos) :=
            mul_le_mul' le_rfl (hgα α hα)
        _ = ENNReal.ofReal (ζ ^ α * (1 + D_tilde) ^ α₀ * B_pos) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hG0_up : sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T) ≤
        ENNReal.ofReal (ζ ^ α * (1 + D_tilde) ^ α₀ * B_zero) := by
      refine hg0.trans (ENNReal.ofReal_le_ofReal ?_)
      calc B_zero = 1 * 1 * B_zero := by ring
        _ ≤ ζ ^ α * (1 + D_tilde) ^ α₀ * B_zero :=
            mul_le_mul_of_nonneg_right (mul_le_mul hζα h1D zero_le_one (by linarith)) hBz
    calc sobolevNorm (α + α₀) (rowRestrict (patchPerturbOp X (U l) φ ε T) l)
        ≤ sobolevNorm (α + α₀) (patchPerturbOp X (U l) φ ε T) :=
          sobolevNorm_rowRestrict_le _ _ l
      _ ≤ ENNReal.ofReal (tameConst 2 (α₁ + α₀) * ‖ε‖ * W_norm) *
            (sobolevNorm (α + α₀) (greenOp (U l : Set (Fin d → ℤ)) T) +
              sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T)) :=
          sobolevNorm_patchPerturbOp_le (by linarith [hα.1]) (by linarith [hα.2]) hW
      _ ≤ ENNReal.ofReal (tameConst 2 (α₁ + α₀) * W_norm) *
            (ENNReal.ofReal (ζ ^ α * (1 + D_tilde) ^ α₀ * B_pos) +
              ENNReal.ofReal (ζ ^ α * (1 + D_tilde) ^ α₀ * B_zero)) := by gcongr
      _ ≤ ENNReal.ofReal (rowBoundConstB α₁ α₀ * W_norm * ζ ^ α * (1 + D_tilde) ^ α₀ *
            (B_pos + B_zero)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (mul_nonneg ht_pos.le hW0)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [rowBoundConstB_def]
          have hnn : 0 ≤ tameConst 2 (α₁ + α₀) * W_norm * ζ ^ α * (1 + D_tilde) ^ α₀ *
              (B_pos + B_zero) := by positivity
          linarith
  · rw [rowRestrict_gluingLOp_eq G U hl T]
    calc sobolevNorm α₀ (rowRestrict (greenOp (U l : Set (Fin d → ℤ)) T) l)
        ≤ sobolevNorm (0 + α₀) (greenOp (U l : Set (Fin d → ℤ)) T) := by
          rw [zero_add]; exact sobolevNorm_rowRestrict_le α₀ _ l
      _ ≤ ENNReal.ofReal ((1 + D_tilde) ^ α₀) *
            sobolevNorm 0 (greenOp (U l : Set (Fin d → ℤ)) T) := hG_smooth 0
      _ ≤ ENNReal.ofReal ((1 + D_tilde) ^ α₀) * ENNReal.ofReal B_zero := mul_le_mul' le_rfl hg0
      _ = ENNReal.ofReal ((1 + D_tilde) ^ α₀ * B_zero) :=
          (ENNReal.ofReal_mul (by positivity)).symm
  · rw [rowRestrict_gluingLOp_eq G U hl T]
    calc sobolevNorm (α + α₀) (rowRestrict (greenOp (U l : Set (Fin d → ℤ)) T) l)
        ≤ sobolevNorm (α + α₀) (greenOp (U l : Set (Fin d → ℤ)) T) :=
          sobolevNorm_rowRestrict_le _ _ l
      _ ≤ ENNReal.ofReal ((1 + D_tilde) ^ α₀) *
            sobolevNorm α (greenOp (U l : Set (Fin d → ℤ)) T) := hG_smooth α
      _ ≤ ENNReal.ofReal ((1 + D_tilde) ^ α₀) * ENNReal.ofReal (ζ ^ α * B_pos) :=
          mul_le_mul' le_rfl (hgα α hα)
      _ = ENNReal.ofReal ((1 + D_tilde) ^ α₀ * ζ ^ α * B_pos) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Rows-estimate aggregation: turns uniform row bounds `∀ l ∈ B, sobolevNorm (α + α₀) M^{{l}} ≤ C`
for `M ∈ M_C^B` (`d < α₀`) into `sobolevNorm α M ≤ ENNReal.ofReal ((rowsConst d α₀).toReal * C)`. -/
theorem gluing_sobolevNorm_bounds {B C : Set (Fin d → ℤ)} {M : L2Op d}
    (hM : InBlockOp B C M) {α α₀ R_row : ℝ} (hα₀ : (d : ℝ) < α₀)
    (hrows : ∀ l ∈ B, sobolevNorm (α + α₀) (rowRestrict M l) ≤ ENNReal.ofReal R_row) :
    sobolevNorm α M ≤ ENNReal.ofReal ((rowsConst d α₀).toReal * R_row) := by
  calc sobolevNorm α M
      ≤ rowsConst d α₀ * ⨆ l ∈ B, sobolevNorm (α + α₀) (rowRestrict M l) :=
        sobolevNorm_le_rowsConst_mul_iSup hM α α₀
    _ ≤ rowsConst d α₀ * ENNReal.ofReal R_row :=
        mul_le_mul' le_rfl (iSup₂_le fun l hl ↦ hrows l hl)
    _ = ENNReal.ofReal ((rowsConst d α₀).toReal * R_row) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal (rowsConst_lt_top d hα₀).ne]

/-- Full-cover `0`-norm gluing theorem: when `L_op ∘L restrictSub T X = restrictOp X + K_op` with
`InBlockOp X X K_op`, `InBlockOp X X L_op`, `sobolevNorm 0 K_op ≤ 1 / 2`, and
`sobolevNorm 0 L_op ≤ L_0`, `T` is invertible on `X` and
`sobolevNorm 0 (greenOp X T) ≤ ENNReal.ofReal (2 * L_0)`. -/
theorem greenOp_zero_bound_of_gluing_cover {X : Finset (Fin d → ℤ)} {T K_op L_op : L2Op d}
    {L_0 : ℝ} (hK_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) K_op)
    (hL_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) L_op)
    (hgl : L_op ∘L restrictSub T (X : Set (Fin d → ℤ)) = restrictOp (X : Set (Fin d → ℤ)) + K_op)
    (hK0 : sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2))
    (hL0 : sobolevNorm 0 L_op ≤ ENNReal.ofReal L_0) :
    IsInvertibleOn (X : Set (Fin d → ℤ)) T ∧
      sobolevNorm 0 (greenOp (X : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal (2 * L_0) := by
  obtain ⟨S, hS_blk, hS_left, _, hS0, _⟩ := one_add_inv_sobolevNorm_le hK_blk hK0
  have hleft : IsLeftInverse (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ))
      (restrictSub T (X : Set (Fin d → ℤ))) (S ∘L L_op) := by
    refine isLeftInverse_iff.mpr ⟨inBlockOp_restrictSub T _, inBlockOp_comp hS_blk hL_blk, ?_⟩
    rw [ContinuousLinearMap.comp_assoc, hgl, hS_left]
  obtain ⟨hinv, hgreen_eq⟩ := isInvertibleOn_of_leftInverse_finite hleft
  refine ⟨hinv, ?_⟩
  rw [hgreen_eq]
  by_cases hL0_nn : 0 ≤ L_0
  · calc sobolevNorm 0 (S ∘L L_op) ≤ sobolevNorm 0 S * sobolevNorm 0 L_op :=
          sobolevNorm_zero_comp_le _ _
      _ ≤ 2 * ENNReal.ofReal L_0 := mul_le_mul' hS0 hL0
      _ = ENNReal.ofReal (2 * L_0) := by
          rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  · push Not at hL0_nn
    have hL_zero : sobolevNorm 0 L_op = 0 :=
      le_antisymm (hL0.trans_eq (ENNReal.ofReal_of_nonpos hL0_nn.le)) zero_le
    have hL_eq : L_op = 0 := (sobolevNorm_eq_zero_iff 0 L_op).mp hL_zero
    simp [hL_eq]

/-- Full-cover `0`-norm and `α`-norm gluing theorem: when
`L_op ∘L restrictSub T X = restrictOp X + K_op` on `X` with `sobolevNorm 0 K_op ≤ 1 / 2`,
`sobolevNorm 0 L_op ≤ L_0`, and `sobolevNorm α K_op ≤ ζ ^ α * K_pos`,
`sobolevNorm α L_op ≤ ζ ^ α * L_pos` for `α ∈ (0, α₁]`, `T` is invertible on `X` with explicit
`0`-norm and `α`-norm bounds controlled by `gluingCoverConst α₁`. -/
theorem greenOp_bounds_of_gluing_cover {X : Finset (Fin d → ℤ)} {T K_op L_op : L2Op d}
    {α₁ ζ L_0 K_pos L_pos : ℝ}
    (hK_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) K_op)
    (hL_blk : InBlockOp (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ)) L_op)
    (hgl : L_op ∘L restrictSub T (X : Set (Fin d → ℤ)) = restrictOp (X : Set (Fin d → ℤ)) + K_op)
    (hζ : 1 ≤ ζ) (hL0_nn : 0 ≤ L_0) (hKp_nn : 0 ≤ K_pos) (hLp_nn : 0 ≤ L_pos)
    (hK0 : sobolevNorm 0 K_op ≤ ENNReal.ofReal (1 / 2))
    (hL0 : sobolevNorm 0 L_op ≤ ENNReal.ofReal L_0)
    (hKα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α K_op ≤ ENNReal.ofReal (ζ ^ α * K_pos))
    (hLα : ∀ α ∈ Set.Ioc (0 : ℝ) α₁, sobolevNorm α L_op ≤ ENNReal.ofReal (ζ ^ α * L_pos)) :
    IsInvertibleOn (X : Set (Fin d → ℤ)) T ∧
      sobolevNorm 0 (greenOp (X : Set (Fin d → ℤ)) T) ≤ ENNReal.ofReal (2 * L_0) ∧
      ∀ α ∈ Set.Ioc (0 : ℝ) α₁,
        sobolevNorm α (greenOp (X : Set (Fin d → ℤ)) T) ≤
          ENNReal.ofReal (gluingCoverConst α₁ * ζ ^ α * (L_0 * (1 + K_pos) + L_pos)) := by
  obtain ⟨S, hS_blk, hS_left, _, hS0, hSα⟩ := one_add_inv_sobolevNorm_le hK_blk hK0
  have hleft : IsLeftInverse (X : Set (Fin d → ℤ)) (X : Set (Fin d → ℤ))
      (restrictSub T (X : Set (Fin d → ℤ))) (S ∘L L_op) := by
    refine isLeftInverse_iff.mpr ⟨inBlockOp_restrictSub T _, inBlockOp_comp hS_blk hL_blk, ?_⟩
    rw [ContinuousLinearMap.comp_assoc, hgl, hS_left]
  obtain ⟨hinv, hgreen_eq⟩ := isInvertibleOn_of_leftInverse_finite hleft
  refine ⟨hinv, ?_, fun α hα ↦ ?_⟩
  · exact (greenOp_zero_bound_of_gluing_cover hK_blk hL_blk hgl hK0 hL0).2
  · rw [hgreen_eq]
    have hζα : 1 ≤ ζ ^ α := Real.one_le_rpow hζ hα.1.le
    have hS_bound : sobolevNorm α S ≤
        ENNReal.ofReal (ζ ^ α * (1 + neumannSeriesConst α₁ * K_pos)) := by
      have hc := neumannSeriesConst_mono hα.2
      have hc_nn := (neumannSeriesConst_pos α₁).le
      calc sobolevNorm α S
          ≤ 1 + ENNReal.ofReal (neumannSeriesConst α) * sobolevNorm α K_op := by
            rw [ofReal_neumannSeriesConst]; exact hSα α hα.1.le
        _ ≤ ENNReal.ofReal (ζ ^ α) +
              ENNReal.ofReal (neumannSeriesConst α₁) * ENNReal.ofReal (ζ ^ α * K_pos) := by
            refine add_le_add ?_ (mul_le_mul' (ENNReal.ofReal_le_ofReal hc) (hKα α hα))
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hζα
        _ = ENNReal.ofReal (ζ ^ α * (1 + neumannSeriesConst α₁ * K_pos)) := by
            rw [← ENNReal.ofReal_mul hc_nn,
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
    have ht := tameConst_mono_right 2 (by omega) hα.2
    have ht_nn := (tameConst_pos (n := 2) (by omega) α₁).le
    have hc_nn := (neumannSeriesConst_pos α₁).le
    calc sobolevNorm α (S ∘L L_op)
        ≤ ENNReal.ofReal (tameConst 2 α) *
            (sobolevNorm 0 L_op * sobolevNorm α S + sobolevNorm 0 S * sobolevNorm α L_op) :=
          sobolevNorm_comp_le hα.1.le S L_op
      _ ≤ ENNReal.ofReal (tameConst 2 α₁) *
            (ENNReal.ofReal L_0 * ENNReal.ofReal (ζ ^ α * (1 + neumannSeriesConst α₁ * K_pos)) +
              ENNReal.ofReal 2 * ENNReal.ofReal (ζ ^ α * L_pos)) := by
          have h2 : sobolevNorm 0 S ≤ ENNReal.ofReal 2 := by simpa using hS0
          gcongr
          exact hLα α hα
      _ ≤ ENNReal.ofReal (gluingCoverConst α₁ * ζ ^ α * (L_0 * (1 + K_pos) + L_pos)) := by
          rw [← ENNReal.ofReal_mul hL0_nn, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_mul ht_nn]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [gluingCoverConst_def]
          have hsub : L_0 * (ζ ^ α * (1 + neumannSeriesConst α₁ * K_pos)) + 2 * (ζ ^ α * L_pos) ≤
              (3 + neumannSeriesConst α₁) * ζ ^ α * (L_0 * (1 + K_pos) + L_pos) := by
            have h1 : 0 ≤ ζ ^ α := by positivity
            have h2 := mul_nonneg (mul_nonneg hL0_nn hc_nn) (mul_nonneg h1 hKp_nn)
            nlinarith [mul_nonneg hL0_nn h1, h2, mul_nonneg hc_nn (mul_nonneg h1 hLp_nn),
              mul_nonneg h1 hLp_nn, mul_nonneg (mul_nonneg hL0_nn h1) hKp_nn]
          nlinarith

end GluingRowAndCoverBounds

end Papers.arxiv_2408_01913
