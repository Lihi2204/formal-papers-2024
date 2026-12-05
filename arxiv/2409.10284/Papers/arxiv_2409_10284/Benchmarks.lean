module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Du, Xianliang Xu, Wang Kong, Ye Li,
   Zhongyi Huang, "Physics-Informed Tailored Finite Point Operator Network for Parametric
   Interface Problems", arXiv:2409.10284, https://arxiv.org/abs/2409.10284. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10284.Convergence

/-!
# Section 5 Benchmark Specifications and Intended-Domain Non-Vacuity Witnesses

Formalizes the 1D and 2D benchmark PDE coefficients and jump/boundary conditions from Section 5 of
Du–Xu–Kong–Li–Huang (`anonymous-submission-latex-2025.tex:409-538`, Eqs. `\eqref{eq1-1d}` and
`\eqref{eq6-2d}`), proves strict positivity and boundedness of each benchmark reaction coefficient,
and constructs concrete non-degenerate two-cell (`M = 2`) `BrokenH2` witnesses with non-constant
coefficients, nonzero interface jumps, and nonzero forcing to instantiate `stability_estimate_1d`,
`singular_stability_estimate_1d`, `convergence_pi_tfponet_1d`, and
`uniform_convergence_pi_tfponet_1d`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2409_10284

/-! ### Section 5.1: One-Dimensional Benchmark Problems (`\eqref{eq1-1d}`) -/

section OneDimBenchmarks

/-- Diffusion coefficient `a(x) = 1` for the **1D smooth** benchmark (`\eqref{eq1-1d}`). -/
def benchmark1DSmoothDiffusion (_t : ℝ) : ℝ := 1

/-- Reaction coefficient `b(x)` for the **1D smooth** benchmark: `1 + e^x` on `(0, 0.5)` and
`1 - ln(x + 1)` on `(0.5, 1)` (`anonymous-submission-latex-2025.tex:422-429`). -/
def benchmark1DSmoothReaction (t : ℝ) : ℝ :=
  if t < 1 / 2 then 1 + Real.exp t else 1 - Real.log (t + 1)

/-- Strict positivity and upper boundedness `0 < b(t) ≤ 1 + exp(1/2)` on `[0, 1]` for the **1D
smooth** benchmark reaction coefficient. -/
theorem benchmark1DSmoothReaction_bounds {t : ℝ} (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < benchmark1DSmoothReaction t ∧ benchmark1DSmoothReaction t ≤ 1 + Real.exp (1 / 2) := by
  dsimp only [benchmark1DSmoothReaction]
  split_ifs with hlt
  · refine ⟨by positivity, ?_⟩
    have hexp : Real.exp t ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr hlt.le
    linarith
  · have hpos : 0 < t + 1 := by linarith
    have hle2 : t + 1 ≤ 2 := by linarith
    have hlog_lt : Real.log (t + 1) < 1 := by
      have h2lt : (2 : ℝ) < Real.exp 1 := by
        have h1 := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      exact (Real.log_lt_iff_lt_exp hpos).mpr (lt_of_le_of_lt hle2 h2lt)
    have hlog_nn : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
    have hexp_nn : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
    exact ⟨by linarith, by linarith⟩

/-- Diffusion coefficient `a(x) = 0.001` for the **1D singular** benchmark
(`anonymous-submission-latex-2025.tex:438`). -/
def benchmark1DSingularDiffusion : ℝ := 1 / 1000

/-- Reaction coefficient `b(x)` for the **1D singular** benchmark: `5` on `(0, 0.5)` and
`0.1 * (4 + 32x)` on `(0.5, 1)` (`anonymous-submission-latex-2025.tex:439-445`). -/
def benchmark1DSingularReaction (t : ℝ) : ℝ :=
  if t < 1 / 2 then 5 else (1 / 10) * (4 + 32 * t)

/-- Coercivity and upper bound `2 ≤ b(t) ≤ 5` on `[0, 1]` for the **1D singular** benchmark. -/
theorem benchmark1DSingularReaction_bounds {t : ℝ} (ht1 : t ≤ 1) :
    2 ≤ benchmark1DSingularReaction t ∧ benchmark1DSingularReaction t ≤ 5 := by
  dsimp only [benchmark1DSingularReaction]
  split_ifs with hlt <;> constructor <;> linarith

/-- Piece-wise diffusion coefficient `a(x)` (`0.001` on `(0, 0.5)`, `1` on `(0.5, 1)`) for the
**1D high-contrast** benchmark (`anonymous-submission-latex-2025.tex:456-462`). -/
def benchmark1DHighContrastDiffusion (t : ℝ) : ℝ :=
  if t < 1 / 2 then 1 / 1000 else 1

/-- Piece-wise reaction coefficient `b(x)` (`2x + 1` on `(0, 0.5)`, `2(1 - x) + 1` on `(0.5, 1)`)
for the **1D high-contrast** benchmark (`anonymous-submission-latex-2025.tex:463-469`). -/
def benchmark1DHighContrastReaction (t : ℝ) : ℝ :=
  if t < 1 / 2 then 2 * t + 1 else 2 * (1 - t) + 1

/-- Coercivity and upper bound `1 ≤ b(t) ≤ 2` on `[0, 1]` for the **1D high-contrast** benchmark.
-/
theorem benchmark1DHighContrastReaction_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ benchmark1DHighContrastReaction t ∧ benchmark1DHighContrastReaction t ≤ 2 := by
  dsimp only [benchmark1DHighContrastReaction]
  split_ifs with hlt <;> constructor <;> linarith

end OneDimBenchmarks

/-! ### Section 5.2: Two-Dimensional Benchmark Problems (`\eqref{eq6-2d}`) -/

section TwoDimBenchmarks

/-- Diffusion coefficient `a(x, y) = 1` for the **2D interface** benchmark
(`anonymous-submission-latex-2025.tex:508`). -/
def benchmark2DInterfaceDiffusion : ℝ := 1

/-- Diffusion coefficient `a(x, y) = 0.001` for the **2D singular** benchmark
(`anonymous-submission-latex-2025.tex:525`). -/
def benchmark2DSingularDiffusion : ℝ := 1 / 1000

/-- Piece-wise reaction coefficient `b(x, y)` (`16` for `x < 0.5`, `1` for `x ≥ 0.5`) on
`[0, 1]^2` (`anonymous-submission-latex-2025.tex:490-496`). -/
def benchmark2DReaction (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if p 0 < 1 / 2 then 16 else 1

/-- Dirichlet boundary data `g_B(x, y)` on `∂([0, 1]^2)` (`2(1 - x)` when `x > 0.5` and
`y ∈ {0, 1}`, and `0` otherwise; `anonymous-submission-latex-2025.tex:498-504`). -/
def benchmark2DBdyData (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if 1 / 2 < p 0 ∧ (p 1 = 0 ∨ p 1 = 1) then 2 * (1 - p 0) else 0

/-- Coercivity and upper bound `1 ≤ b(x, y) ≤ 16` for the 2D benchmark reaction coefficient. -/
theorem benchmark2DReaction_bounds (p : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ benchmark2DReaction p ∧ benchmark2DReaction p ≤ 16 := by
  dsimp only [benchmark2DReaction]
  split_ifs <;> constructor <;> norm_num

end TwoDimBenchmarks

/-! ### Intended-Domain Non-Vacuity Witnesses on a Two-Cell Interface Mesh (`M = 2`) -/

section NonVacuityWitnesses

/-- Two-cell partition `x = (0, 1/2, 1)` of `[0, 1]` with interface node `x_1 = 1/2`. -/
def benchmarkMesh : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- Proof that `benchmarkMesh` is a strict interval subdivision of `[0, 1]`. -/
theorem benchmarkMesh_subdivision : Order.IsStrictIntervalSubdivision benchmarkMesh 0 1 := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨fun i j hij ↦ ?_, by simp [benchmarkMesh],
    by simp [benchmarkMesh]⟩
  fin_cases i <;> fin_cases j <;> simp_all [benchmarkMesh]; norm_num

/-- Non-constant smooth reaction coefficient `c(t) = 1 + t^2` on `[0, 1]`. -/
def benchmarkCoeff (t : ℝ) : ℝ := 1 + t ^ 2

theorem benchmarkCoeff_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ benchmarkCoeff t ∧ benchmarkCoeff t ≤ 2 := by
  dsimp only [benchmarkCoeff]
  have hsq_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hsq_le : t ^ 2 ≤ 1 := by nlinarith
  exact ⟨by linarith, by linarith⟩

theorem benchmarkCoeff_secondDeriv (t : ℝ) :
    ContDiffAt ℝ 2 benchmarkCoeff t ∧ |deriv (deriv benchmarkCoeff) t| ≤ 2 := by
  refine ⟨((contDiff_const (𝕜 := ℝ)).add ((contDiff_id (𝕜 := ℝ)).pow 2)).contDiffAt, ?_⟩
  have hd1 : deriv benchmarkCoeff = fun s ↦ 2 * s := funext fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * s) s := by
      convert (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s) using 1
      ring
    exact hd.deriv
  have hd2 : deriv (deriv benchmarkCoeff) t = 2 := by
    rw [hd1]
    have hd : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    exact hd.deriv
  rw [hd2]
  norm_num

private lemma exists_poly_wkp {a b : ℝ} (φ : ℝ → ℝ) (hφ : ContDiff ℝ ⊤ φ) :
    ∃ w : TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 2,
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Set.Ioo a b)] φ ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo a b)] deriv φ ∧
      (fun t ↦ TauCeti.Wkp.iteratedGradient 1 w t 1) =ᵐ[
        volume.restrict (Set.Ioo a b)] iteratedDeriv 2 φ := by
  have hmem : ∀ g : ℝ → ℝ, Continuous g → MemLp g 2 (volume.restrict (Set.Ioo a b)) := fun g hg ↦
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
      ((hg.pow 2).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  have h0 : MemLp φ 2 (volume.restrict (Set.Ioo a b)) := hmem φ hφ.continuous
  have h1 : MemLp (deriv φ) 2 (volume.restrict (Set.Ioo a b)) := by
    have hc1 : Continuous (deriv φ) := by
      rw [← iteratedDeriv_one]
      exact hφ.continuous_iteratedDeriv 1 le_top
    exact hmem (deriv φ) hc1
  have h2 : MemLp (iteratedDeriv 2 φ) 2 (volume.restrict (Set.Ioo a b)) :=
    hmem (iteratedDeriv 2 φ) (hφ.continuous_iteratedDeriv 2 le_top)
  exact TauCeti.Wkp.exists_two_of_contDiffOn
    ((hφ.contDiffOn (s := Set.Ioo a b)).of_le (by norm_num)) h0 h1 h2

/-- **Joint Intended-Domain Non-Vacuity Witness for Repaired Theorems 1 and 2**:
There exist a non-degenerate two-cell interface problem (`M = 2`, `[0, 1]`, interface `Γ = {0.5}`,
non-constant reaction coefficient `c(t) = 1 + t^2`) and nontrivial `BrokenH2 benchmarkMesh`
functions `uExact` and `uApprox` (`uExact ≠ 0`, `uApprox ≠ 0`, nonzero jump `[uExact]|_{0.5} = 1`,
nonzero forcing `f`) satisfying every hypothesis of `convergence_pi_tfponet_1d` and
`uniform_convergence_pi_tfponet_1d`. -/
theorem exists_nontrivial_interface_witness (eps : ℝ) (heps0 : 0 < eps) :
    ∃ (f gD gN : ℝ → ℝ) (uExact uApprox : BrokenH2 benchmarkMesh),
      uExact ≠ 0 ∧
      uApprox ≠ 0 ∧
      interiorJump benchmarkMesh_subdivision uExact ⟨0, by norm_num⟩ = 1 ∧
      ContinuousOn f (Set.Icc 0 1) ∧
      (∀ j : Fin 2, ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh j : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
          benchmarkCoeff t * TauCeti.Wkp.value 2 (uExact j) t = f t) ∧
      (∀ i ∈ ({⟨0, by norm_num⟩} : Finset (Fin 1)),
        interiorJump benchmarkMesh_subdivision uExact i = gD (interiorNode benchmarkMesh i) ∧
        eps * interiorDerivJump benchmarkMesh_subdivision uExact i =
          gN (interiorNode benchmarkMesh i)) ∧
      leftBdyTrace benchmarkMesh_subdivision (by norm_num) uExact = 0 ∧
      rightBdyTrace benchmarkMesh_subdivision (by norm_num) uExact = 0 ∧
      (∀ j : Fin 2, ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh j : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1 +
          cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) j t *
            TauCeti.Wkp.value 2 (uApprox j) t = f t) := by
  let φ₀ : ℝ → ℝ := fun t ↦ 2 * t
  let φ₁ : ℝ → ℝ := fun t ↦ 4 * (1 - t) + (5 / (8 * eps)) * (t - 1 / 2) * (t - 1)
  have hφ₀_c : ContDiff ℝ ⊤ φ₀ := contDiff_const.mul contDiff_id
  have hφ₁_c : ContDiff ℝ ⊤ φ₁ :=
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).add
      ((contDiff_const.mul (contDiff_id.sub contDiff_const)).mul (contDiff_id.sub contDiff_const))
  have hlt0 : benchmarkMesh (0 : Fin 2).castSucc < benchmarkMesh (0 : Fin 2).succ := by
    simp [benchmarkMesh]
  have hlt1 : benchmarkMesh (1 : Fin 2).castSucc < benchmarkMesh (1 : Fin 2).succ := by
    simp [benchmarkMesh]; norm_num
  obtain ⟨w₀, hw₀_v, hw₀_g, hw₀_g2⟩ := exists_poly_wkp φ₀ hφ₀_c
  obtain ⟨w₁, hw₁_v, hw₁_g, hw₁_g2⟩ := exists_poly_wkp φ₁ hφ₁_c
  let uExact : BrokenH2 benchmarkMesh := fun j ↦
    match j with
    | ⟨0, _⟩ => w₀
    | ⟨1, _⟩ => w₁
  let f : ℝ → ℝ := fun t ↦
    if t < 1 / 2 then benchmarkCoeff t * φ₀ t else -5 / 4 + benchmarkCoeff t * φ₁ t
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    have hsplit : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
      ext t
      simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro h
        by_cases hlt : t ≤ 1 / 2
        · exact Or.inl ⟨h.1, hlt⟩
        · exact Or.inr ⟨le_of_not_ge hlt, h.2⟩
      · rintro (h | h) <;> constructor <;> linarith
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine (((continuous_id.pow 2).const_add (1 : ℝ)).mul
        hφ₀_c.continuous).continuousOn.congr fun t ht ↦ ?_
      dsimp only [f, benchmarkCoeff]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · simp [φ₀, φ₁]; norm_num
      · simp only [hlt, ↓reduceIte, Pi.mul_apply, Pi.pow_apply, id_eq]
    · refine ((((continuous_id.pow 2).const_add (1 : ℝ)).mul
        hφ₁_c.continuous).const_add (-5 / 4 : ℝ)).continuousOn.congr fun t ht ↦ ?_
      dsimp only [f, benchmarkCoeff]
      simp only [not_lt.mpr ht.1, ↓reduceIte, Pi.mul_apply, Pi.pow_apply, id_eq]
  have hrep0 : ∀ t ∈ Set.Icc (benchmarkMesh (0 : Fin 2).castSucc) (benchmarkMesh (0 : Fin 2).succ),
      cellRep benchmarkMesh_subdivision uExact 0 t = φ₀ t := by
    intro t ht
    let wc : C(Set.Icc (benchmarkMesh (0 : Fin 2).castSucc) (benchmarkMesh (0 : Fin 2).succ), ℝ) :=
      ⟨fun s ↦ φ₀ s.1, hφ₀_c.continuous.continuousOn.domRestrict⟩
    have hae : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (uExact 0)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (benchmarkMesh (0 : Fin 2).castSucc)
          (benchmarkMesh (0 : Fin 2).succ))]
        fun s ↦ wc (Set.projIcc (benchmarkMesh (0 : Fin 2).castSucc)
          (benchmarkMesh (0 : Fin 2).succ) hlt0.le s) := by
      filter_upwards [hw₀_v, ae_restrict_mem measurableSet_Ioo] with s hs hsI
      change (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 w₀) : ℝ → ℝ) s =
        wc (Set.projIcc (benchmarkMesh (0 : Fin 2).castSucc)
          (benchmarkMesh (0 : Fin 2).succ) hlt0.le s)
      rw [TauCeti.Wkp.value_lowerOrder_one w₀, hs,
        Set.projIcc_of_mem hlt0.le (Set.Ioo_subset_Icc_self hsI)]; rfl
    rw [cellRep_def, (TauCeti.W1p.intervalRepresentativeL_eq_iff hlt0 _ wc).2 hae,
      Set.projIcc_of_mem hlt0.le ht]; rfl
  have hrep1 : ∀ t ∈ Set.Icc (benchmarkMesh (1 : Fin 2).castSucc) (benchmarkMesh (1 : Fin 2).succ),
      cellRep benchmarkMesh_subdivision uExact 1 t = φ₁ t := by
    intro t ht
    let wc : C(Set.Icc (benchmarkMesh (1 : Fin 2).castSucc) (benchmarkMesh (1 : Fin 2).succ), ℝ) :=
      ⟨fun s ↦ φ₁ s.1, hφ₁_c.continuous.continuousOn.domRestrict⟩
    have hae : (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 (uExact 1)) : ℝ → ℝ) =ᵐ[
        volume.restrict (Set.Ioo (benchmarkMesh (1 : Fin 2).castSucc)
          (benchmarkMesh (1 : Fin 2).succ))]
        fun s ↦ wc (Set.projIcc (benchmarkMesh (1 : Fin 2).castSucc)
          (benchmarkMesh (1 : Fin 2).succ) hlt1.le s) := by
      filter_upwards [hw₁_v, ae_restrict_mem measurableSet_Ioo] with s hs hsI
      change (TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 w₁) : ℝ → ℝ) s =
        wc (Set.projIcc (benchmarkMesh (1 : Fin 2).castSucc)
          (benchmarkMesh (1 : Fin 2).succ) hlt1.le s)
      rw [TauCeti.Wkp.value_lowerOrder_one w₁, hs,
        Set.projIcc_of_mem hlt1.le (Set.Ioo_subset_Icc_self hsI)]; rfl
    rw [cellRep_def, (TauCeti.W1p.intervalRepresentativeL_eq_iff hlt1 _ wc).2 hae,
      Set.projIcc_of_mem hlt1.le ht]; rfl
  have hL0 : leftTrace benchmarkMesh_subdivision uExact 0 = 0 := by
    rw [← cellRep_left benchmarkMesh_subdivision uExact 0,
      hrep0 _ (Set.left_mem_Icc.2 hlt0.le)]
    simp [benchmarkMesh, φ₀]
  have hR0 : rightTrace benchmarkMesh_subdivision uExact 0 = 1 := by
    rw [← cellRep_right benchmarkMesh_subdivision uExact 0,
      hrep0 _ (Set.right_mem_Icc.2 hlt0.le)]
    simp [benchmarkMesh, φ₀]
  have hL1 : leftTrace benchmarkMesh_subdivision uExact 1 = 2 := by
    rw [← cellRep_left benchmarkMesh_subdivision uExact 1,
      hrep1 _ (Set.left_mem_Icc.2 hlt1.le)]
    simp [benchmarkMesh, φ₁]; norm_num
  have hR1 : rightTrace benchmarkMesh_subdivision uExact 1 = 0 := by
    rw [← cellRep_right benchmarkMesh_subdivision uExact 1,
      hrep1 _ (Set.right_mem_Icc.2 hlt1.le)]
    simp [benchmarkMesh, φ₁]
  have hjmp_val : interiorJump benchmarkMesh_subdivision uExact ⟨0, by norm_num⟩ = 1 := by
    rw [interiorJump_def]
    have hrc : interiorRightCell (⟨0, by norm_num⟩ : Fin 1) = (1 : Fin 2) := by ext; rfl
    have hlc : interiorLeftCell (⟨0, by norm_num⟩ : Fin 1) = (0 : Fin 2) := by ext; rfl
    rw [hrc, hlc, hL1, hR0]; norm_num
  have huEx_ne : uExact ≠ 0 := by
    intro h0
    rw [h0, interiorJump_zero] at hjmp_val
    norm_num at hjmp_val
  have hpdeEx : ∀ j : Fin 2, ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (uExact j) t 1 +
        benchmarkCoeff t * TauCeti.Wkp.value 2 (uExact j) t = f t := by
    intro j
    fin_cases j
    · change ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh 0 : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 w₀ t 1 +
          benchmarkCoeff t * TauCeti.Wkp.value 2 w₀ t = f t
      simp only [coe_cellInterval]
      filter_upwards [hw₀_v, hw₀_g2, ae_restrict_mem measurableSet_Ioo] with t hv hg2 htI
      have hlt_half : t < 1 / 2 := by simpa [benchmarkMesh] using htI.2
      have hd2 : iteratedDeriv 2 φ₀ t = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv φ₀ = fun _ ↦ (2 : ℝ) := funext fun s ↦ by
          have hd : HasDerivAt (fun r : ℝ ↦ 2 * r) (2 : ℝ) s := by
            simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
          exact hd.deriv
        rw [hd1]; simp
      rw [hv, hg2, hd2]
      dsimp only [f]; simp only [hlt_half, ↓reduceIte]; ring
    · change ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh 1 : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 w₁ t 1 +
          benchmarkCoeff t * TauCeti.Wkp.value 2 w₁ t = f t
      simp only [coe_cellInterval]
      filter_upwards [hw₁_v, hw₁_g2, ae_restrict_mem measurableSet_Ioo] with t hv hg2 htI
      have hgt_half : 1 / 2 < t := by simpa [benchmarkMesh] using htI.1
      have hd2 : iteratedDeriv 2 φ₁ t = 5 / (4 * eps) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hd1 : deriv φ₁ = fun s ↦ -4 + (5 / (8 * eps)) * (2 * s - 3 / 2) := funext fun s ↦ by
          have h1 : HasDerivAt (fun r : ℝ ↦ 4 * (1 - r)) (-4 : ℝ) s := by
            have h1' : HasDerivAt (fun r : ℝ ↦ 1 - r) (-1 : ℝ) s := by
              simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
            simpa using h1'.const_mul (4 : ℝ)
          have h2 : HasDerivAt (fun r : ℝ ↦ (5 / (8 * eps)) * (r - 1 / 2) * (r - 1))
              ((5 / (8 * eps)) * (2 * s - 3 / 2)) s := by
            have ha : HasDerivAt (fun r : ℝ ↦ (5 / (8 * eps)) * (r - 1 / 2)) (5 / (8 * eps)) s := by
              simpa using ((hasDerivAt_id s).sub_const (1 / 2 : ℝ)).const_mul (5 / (8 * eps))
            have hb : HasDerivAt (fun r : ℝ ↦ r - 1) (1 : ℝ) s := by
              simpa using (hasDerivAt_id s).sub_const (1 : ℝ)
            convert ha.mul hb using 1
            ring
          exact (h1.add h2).deriv
        rw [hd1]
        have hd2' : HasDerivAt (fun s : ℝ ↦ -4 + (5 / (8 * eps)) * (2 * s - 3 / 2))
            (5 / (4 * eps)) t := by
          have hs : HasDerivAt (fun s : ℝ ↦ 2 * s - 3 / 2) 2 t := by
            simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (3 / 2 : ℝ)
          convert (hs.const_mul (5 / (8 * eps))).const_add (-4 : ℝ) using 1
          ring
        exact hd2'.deriv
      rw [hv, hg2, hd2]
      dsimp only [f]; simp only [not_lt.mpr hgt_half.le, ↓reduceIte]
      field_simp [heps0.ne']
  have hch0_pos : ∀ t ∈ Set.Icc (benchmarkMesh (0 : Fin 2).castSucc)
      (benchmarkMesh (0 : Fin 2).succ),
      0 < cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) 0 t := by
    intro t ht
    have hbd := cellLinearCoeff_bounds (cCell := fun _ ↦ benchmarkCoeff) hlt0 (c₀ := 1) (C₀ := 2)
      ⟨by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num,
       by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num⟩
      ⟨by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num,
       by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num⟩ t ht
    linarith
  have hch1_pos : ∀ t ∈ Set.Icc (benchmarkMesh (1 : Fin 2).castSucc)
      (benchmarkMesh (1 : Fin 2).succ),
      0 < cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) 1 t := by
    intro t ht
    have hbd := cellLinearCoeff_bounds (cCell := fun _ ↦ benchmarkCoeff) hlt1 (c₀ := 1) (C₀ := 2)
      ⟨by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num,
       by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num⟩
      ⟨by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num,
       by dsimp [benchmarkMesh, benchmarkCoeff]; norm_num⟩ t ht
    linarith
  let p₀ : ℝ := (benchmarkCoeff (benchmarkMesh (0 : Fin 2).succ) -
    benchmarkCoeff (benchmarkMesh (0 : Fin 2).castSucc)) / cellWidth benchmarkMesh 0
  let q₀ : ℝ := benchmarkCoeff (benchmarkMesh (0 : Fin 2).castSucc) -
    p₀ * benchmarkMesh (0 : Fin 2).castSucc
  let p₁ : ℝ := (benchmarkCoeff (benchmarkMesh (1 : Fin 2).succ) -
    benchmarkCoeff (benchmarkMesh (1 : Fin 2).castSucc)) / cellWidth benchmarkMesh 1
  let q₁ : ℝ := benchmarkCoeff (benchmarkMesh (1 : Fin 2).castSucc) -
    p₁ * benchmarkMesh (1 : Fin 2).castSucc
  have hlin0 : ∀ t : ℝ, cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) 0 t = p₀ * t + q₀ :=
    fun t ↦ by
      rw [cellLinearCoeff_def, Real.endpointLinearInterp_def]
      dsimp only [p₀, q₀]; rw [cellWidth_def]
      field_simp [(cellWidth_pos benchmarkMesh_subdivision 0).ne']; ring
  have hlin1 : ∀ t : ℝ, cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) 1 t = p₁ * t + q₁ :=
    fun t ↦ by
      rw [cellLinearCoeff_def, Real.endpointLinearInterp_def]
      dsimp only [p₁, q₁]; rw [cellWidth_def]
      field_simp [(cellWidth_pos benchmarkMesh_subdivision 1).ne']; ring
  have hc_pq0 : ∀ t ∈ Set.Icc (benchmarkMesh (0 : Fin 2).castSucc) (benchmarkMesh (0 : Fin 2).succ),
      0 ≤ (p₀ / eps) * t + (q₀ / eps) := fun t ht ↦ by
    have hpos : 0 < p₀ * t + q₀ := by rw [← hlin0 t]; exact hch0_pos t ht
    have heq : (p₀ / eps) * t + (q₀ / eps) = (p₀ * t + q₀) / eps := by ring
    rw [heq]; exact div_nonneg hpos.le heps0.le
  have hc_pq1 : ∀ t ∈ Set.Icc (benchmarkMesh (1 : Fin 2).castSucc) (benchmarkMesh (1 : Fin 2).succ),
      0 ≤ (p₁ / eps) * t + (q₁ / eps) := fun t ht ↦ by
    have hpos : 0 < p₁ * t + q₁ := by rw [← hlin1 t]; exact hch1_pos t ht
    have heq : (p₁ / eps) * t + (q₁ / eps) = (p₁ * t + q₁) / eps := by ring
    rw [heq]; exact div_nonneg hpos.le heps0.le
  have hf_sub0 : ContinuousOn (fun t ↦ f t / eps)
      (Set.Icc (benchmarkMesh (0 : Fin 2).castSucc) (benchmarkMesh (0 : Fin 2).succ)) :=
    (hf_cont.mono (cellIcc_subset_Icc benchmarkMesh_subdivision 0)).div_const eps
  have hf_sub1 : ContinuousOn (fun t ↦ f t / eps)
      (Set.Icc (benchmarkMesh (1 : Fin 2).castSucc) (benchmarkMesh (1 : Fin 2).succ)) :=
    (hf_cont.mono (cellIcc_subset_Icc benchmarkMesh_subdivision 1)).div_const eps
  obtain ⟨v₀, hv₀_v, _, hv₀_g2⟩ :=
    exists_wkp_localReconstruct1D 1 0 hlt0 hc_pq0 hf_sub0
  obtain ⟨v₁, hv₁_v, _, hv₁_g2⟩ :=
    exists_wkp_localReconstruct1D 0 1 hlt1 hc_pq1 hf_sub1
  let uApprox : BrokenH2 benchmarkMesh := fun j ↦
    match j with
    | ⟨0, _⟩ => v₀
    | ⟨1, _⟩ => v₁
  have hpdeAp : ∀ j : Fin 2, ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (uApprox j) t 1 +
        cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) j t *
          TauCeti.Wkp.value 2 (uApprox j) t = f t := by
    intro j
    fin_cases j
    · have hode := ode_localReconstruct1D (1 : ℝ) 0 hlt0 hc_pq0 hf_sub0
      change ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh 0 : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 v₀ t 1 +
          cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) 0 t *
            TauCeti.Wkp.value 2 v₀ t = f t
      simp only [coe_cellInterval]
      filter_upwards [hv₀_v, hv₀_g2, ae_restrict_mem measurableSet_Ioo] with t hv hg2 htI
      rw [hv, hg2, hlin0 t]
      have hd2_eq : iteratedDeriv 2 (localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
          (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps)) t =
          deriv (deriv (localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
            (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps))) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hd2_eq]
      have ht_ode := hode t htI
      have hmul : eps * (-deriv (deriv (localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
          (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps))) t +
          ((p₀ / eps) * t + (q₀ / eps)) * localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
            (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps) t) =
          eps * (f t / eps) := congrArg (eps * ·) ht_ode
      have hlhs : eps * (-deriv (deriv (localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
          (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps))) t +
          ((p₀ / eps) * t + (q₀ / eps)) * localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
            (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps) t) =
          -eps * deriv (deriv (localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
            (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps))) t +
          (p₀ * t + q₀) * localReconstruct1D (benchmarkMesh (0 : Fin 2).castSucc)
            (benchmarkMesh (0 : Fin 2).succ) (p₀ / eps) (q₀ / eps) 1 0 (fun s ↦ f s / eps) t := by
        field_simp [heps0.ne']
      rw [hlhs, mul_div_cancel₀ _ heps0.ne'] at hmul
      exact hmul
    · have hode := ode_localReconstruct1D (0 : ℝ) 1 hlt1 hc_pq1 hf_sub1
      change ∀ᵐ t ∂volume.restrict (cellInterval benchmarkMesh 1 : Set ℝ),
        -eps * TauCeti.Wkp.iteratedGradient 1 v₁ t 1 +
          cellLinearCoeff benchmarkMesh (fun _ ↦ benchmarkCoeff) 1 t *
            TauCeti.Wkp.value 2 v₁ t = f t
      simp only [coe_cellInterval]
      filter_upwards [hv₁_v, hv₁_g2, ae_restrict_mem measurableSet_Ioo] with t hv hg2 htI
      rw [hv, hg2, hlin1 t]
      have hd2_eq : iteratedDeriv 2 (localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
          (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps)) t =
          deriv (deriv (localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
            (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps))) t := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [hd2_eq]
      have ht_ode := hode t htI
      have hmul : eps * (-deriv (deriv (localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
          (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps))) t +
          ((p₁ / eps) * t + (q₁ / eps)) * localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
            (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps) t) =
          eps * (f t / eps) := congrArg (eps * ·) ht_ode
      have hlhs : eps * (-deriv (deriv (localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
          (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps))) t +
          ((p₁ / eps) * t + (q₁ / eps)) * localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
            (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps) t) =
          -eps * deriv (deriv (localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
            (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps))) t +
          (p₁ * t + q₁) * localReconstruct1D (benchmarkMesh (1 : Fin 2).castSucc)
            (benchmarkMesh (1 : Fin 2).succ) (p₁ / eps) (q₁ / eps) 0 1 (fun s ↦ f s / eps) t := by
        field_simp [heps0.ne']
      rw [hlhs, mul_div_cancel₀ _ heps0.ne'] at hmul
      exact hmul
  have huAp_ne : uApprox ≠ 0 := by
    intro h0
    have hae0 : (0 : ℝ → ℝ) =ᵐ[volume.restrict (cellInterval benchmarkMesh 0 : Set ℝ)] f := by
      have hv0 : (TauCeti.Wkp.value 2 (0 : TauCeti.Wkp volume
          (cellInterval benchmarkMesh 0) 2 2) : ℝ → ℝ) =ᵐ[
          volume.restrict (cellInterval benchmarkMesh 0 : Set ℝ)] 0 := by
        rw [← TauCeti.Wkp.valueL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
      have hg0 : (TauCeti.Wkp.iteratedGradient 1 (0 : TauCeti.Wkp volume
          (cellInterval benchmarkMesh 0) 2 2) : ℝ → ℝ →L[ℝ] ℝ) =ᵐ[
          volume.restrict (cellInterval benchmarkMesh 0 : Set ℝ)] 0 := by
        rw [← TauCeti.Wkp.iteratedGradientL_apply, map_zero]; exact Lp.coeFn_zero _ _ _
      filter_upwards [hpdeAp 0, hv0, hg0] with t ht hv hg
      have hu0 : uApprox 0 = 0 := congrFun h0 0
      rw [hu0, hv, hg] at ht
      simp only [Pi.zero_apply, zero_apply, mul_zero, zero_add] at ht
      change (0 : ℝ) = f t
      linarith
    have hpos_int : 0 < ∫ t in (benchmarkMesh (0 : Fin 2).castSucc)..
        (benchmarkMesh (0 : Fin 2).succ), f t := by
      refine intervalIntegral.integral_pos hlt0
        (hf_cont.mono (cellIcc_subset_Icc benchmarkMesh_subdivision 0))
        (fun t ht ↦ ?_) ⟨1 / 4, ?_, ?_⟩
      · have ht0_lt : 0 < t := by simpa [benchmarkMesh] using ht.1
        have ht0 : 0 ≤ t := ht0_lt.le
        have ht1 : t ≤ 1 / 2 := by simpa [benchmarkMesh] using ht.2
        dsimp only [f]; split_ifs with hlt
        · exact mul_nonneg (by dsimp [benchmarkCoeff]; positivity) (by dsimp [φ₀]; linarith)
        · have hteq : t = 1 / 2 := le_antisymm ht1 (not_lt.mp hlt)
          rw [hteq]; dsimp only [benchmarkCoeff, φ₁]; norm_num
      · dsimp only [benchmarkMesh]; rw [Set.mem_Icc]; constructor <;> norm_num
      · dsimp only [f, benchmarkCoeff, φ₀]
        simp only [show (1 / 4 : ℝ) < 1 / 2 by norm_num, ↓reduceIte]
        norm_num
    have hzero_int : ∫ t in (benchmarkMesh (0 : Fin 2).castSucc)..
        (benchmarkMesh (0 : Fin 2).succ), f t = 0 := by
      rw [intervalIntegral.integral_of_le hlt0.le, ← restrict_Ioo_eq_restrict_Ioc,
        ← coe_cellInterval, ← integral_congr_ae hae0]
      simp only [Pi.zero_apply, integral_zero]
    linarith
  let gD : ℝ → ℝ := fun _ ↦ 1
  let gN : ℝ → ℝ := fun _ ↦
    eps * interiorDerivJump benchmarkMesh_subdivision uExact ⟨0, by norm_num⟩
  refine ⟨f, gD, gN, uExact, uApprox, huEx_ne, huAp_ne, hjmp_val, hf_cont, hpdeEx, ?_, ?_, ?_,
    hpdeAp⟩
  · intro i hi
    fin_cases i
    exact ⟨hjmp_val, rfl⟩
  · rw [leftBdyTrace_def]; exact hL0
  · rw [rightBdyTrace_def]; exact hR1

/-- **Concrete Instantiation of Repaired Theorems 1 and 2 on `benchmarkMesh`**:
demonstrates that `convergence_pi_tfponet_1d` and `uniform_convergence_pi_tfponet_1d` are jointly
inhabited on the non-degenerate two-cell interface problem constructed above. -/
theorem instantiated_convergence_theorems_benchmark :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      (∃ (f₁ gD₁ gN₁ : ℝ → ℝ) (uExact₁ uApprox₁ : BrokenH2 benchmarkMesh),
        uExact₁ ≠ 0 ∧ uApprox₁ ≠ 0 ∧
        brokenH2Norm (uApprox₁ - uExact₁) ≤
          C₁ * meshSize (by norm_num : 0 < 2) benchmarkMesh ^ 2 *
              (Real.sqrt (∑ j : Fin 2,
                  ∫ t in (benchmarkMesh j.castSucc)..(benchmarkMesh j.succ), f₁ t ^ 2) +
                interfaceSupNorm benchmarkMesh {⟨0, by norm_num⟩} gD₁ +
                interfaceSupNorm benchmarkMesh {⟨0, by norm_num⟩} gN₁) +
            C₁ * Real.sqrt (lossC benchmarkMesh_subdivision ∅ uApprox₁ +
              lossB benchmarkMesh_subdivision (by norm_num) uApprox₁ +
              lossJ benchmarkMesh_subdivision {⟨0, by norm_num⟩} gD₁ gN₁ uApprox₁)) ∧
      (∀ (eps : ℝ) (_heps0 : 0 < eps) (_heps1 : eps ≤ 1),
        ∃ (f gD gN : ℝ → ℝ) (uExact uApprox : BrokenH2 benchmarkMesh),
          uExact ≠ 0 ∧ uApprox ≠ 0 ∧
          brokenEpsNorm eps (uApprox - uExact) ≤
            C₂ * meshSize (by norm_num : 0 < 2) benchmarkMesh ^ 2 *
                (Real.sqrt (∑ j : Fin 2,
                    ∫ t in (benchmarkMesh j.castSucc)..(benchmarkMesh j.succ), f t ^ 2) +
                  (1 / Real.sqrt (Real.sqrt eps)) *
                    (interfaceSupNorm benchmarkMesh {⟨0, by norm_num⟩} gD +
                      interfaceSupNorm benchmarkMesh {⟨0, by norm_num⟩} gN)) +
              C₂ * (1 / Real.sqrt (Real.sqrt eps)) *
                Real.sqrt (singularLossC benchmarkMesh_subdivision ∅ eps uApprox +
                  lossB benchmarkMesh_subdivision (by norm_num) uApprox +
                  singularLossJ benchmarkMesh_subdivision {⟨0, by norm_num⟩} eps gD gN
                    uApprox)) := by
  have hcCont : ContinuousOn benchmarkCoeff (Set.Icc 0 1) :=
    continuousOn_const.add (continuousOn_id.pow 2)
  obtain ⟨C₁, hC₁, hthm1⟩ := convergence_pi_tfponet_1d benchmarkMesh_subdivision (by norm_num)
    ∅ {⟨0, by norm_num⟩} (fun i ↦ by fin_cases i; exact Or.inr (Finset.mem_singleton_self _))
    hcCont (fun t ht ↦ zero_le_one.trans (benchmarkCoeff_bounds ht.1 ht.2).1)
    (fun t ht ↦ (benchmarkCoeff_bounds ht.1 ht.2).2) (by norm_num)
    (fun _ t _ ↦ benchmarkCoeff_secondDeriv t)
  obtain ⟨C₂, hC₂, hthm2⟩ := uniform_convergence_pi_tfponet_1d benchmarkMesh_subdivision
    (by norm_num) ∅ {⟨0, by norm_num⟩}
    (fun i ↦ by fin_cases i; exact Or.inr (Finset.mem_singleton_self _))
    hcCont (fun t ht ↦ (benchmarkCoeff_bounds ht.1 ht.2).1)
    (fun t ht ↦ (benchmarkCoeff_bounds ht.1 ht.2).2) (by norm_num) (by norm_num)
    (fun _ t _ ↦ benchmarkCoeff_secondDeriv t)
  refine ⟨C₁, C₂, hC₁, hC₂, ?_, fun eps heps0 heps1 ↦ ?_⟩
  · obtain ⟨f₁, gD₁, gN₁, uExact₁, uApprox₁, huEx1_ne, huAp1_ne, _, hfCont1, hpdeE1, hjmpΓ1,
      hL1, hR1, hpdeA1⟩ := exists_nontrivial_interface_witness 1 one_pos
    have hb1 := hthm1 f₁ gD₁ gN₁ hfCont1 uExact₁ uApprox₁
      (fun j ↦ by filter_upwards [hpdeE1 j] with t ht; simpa only [neg_mul, one_mul] using ht)
      (by simp)
      (fun i hi ↦ by
        have h := hjmpΓ1 i hi
        simpa only [one_mul] using h)
      hL1 hR1
      (fun j ↦ by filter_upwards [hpdeA1 j] with t ht; simpa only [neg_mul, one_mul] using ht)
    exact ⟨f₁, gD₁, gN₁, uExact₁, uApprox₁, huEx1_ne, huAp1_ne, hb1⟩
  · obtain ⟨f, gD, gN, uExact, uApprox, huEx_ne, huAp_ne, _, hfCont, hpdeE, hjmpΓ, hL, hR, hpdeA⟩ :=
      exists_nontrivial_interface_witness eps heps0
    have hb2 := hthm2 eps heps0 heps1 f gD gN hfCont uExact uApprox hpdeE (by simp) hjmpΓ
      hL hR hpdeA
    exact ⟨f, gD, gN, uExact, uApprox, huEx_ne, huAp_ne, hb2⟩

end NonVacuityWitnesses

end Papers.arxiv_2409_10284

end
