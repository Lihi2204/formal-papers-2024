module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.Comparison
public import Papers.arxiv_2410_00530.Existence

/-!
# Viscosity Solutions, Lax–Oleinik Envelope Characterization, and Perron Solutions

This module combines existence and comparison for the discounted global Eikonal equation into
existential-uniqueness and regularity corollaries on compact and complete metric spaces, defines
global-slope test-function viscosity subsolutions, supersolutions, and solutions, proves their
equivalence with pointwise subsolutions, supersolutions, and solutions, characterizes the asymptotic
Lax–Oleinik operator `T^∞` as the supremum of dominated subsolutions (and of dominated solutions on
supersolutions), and constructs the maximal (Perron) solution for both `lam > 0` and `lam = 0`
under `(H₀)`, following Sections 3.3 and 4 of Lê and Tapia-García (`arXiv:2410.00530v1`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».existsUnique_isRealSolution_compact`,
  `Papers.«arxiv-2410.00530».existsUnique_isRealSolution_complete`: combined existence, uniqueness,
  boundedness, and Lipschitz regularity for `lam > 0` and bounded data on compact and complete
  metric spaces (Proposition 3.13(ii) and Corollary 3.15).
- `Papers.«arxiv-2410.00530».IsViscositySubsolution`,
  `Papers.«arxiv-2410.00530».IsViscositySupersolution`,
  `Papers.«arxiv-2410.00530».IsViscositySolution`: global-slope test-function viscosity notions
  (Definition 4.1).
- `Papers.«arxiv-2410.00530».isViscositySubsolution_iff_isRealSubsolution`,
  `Papers.«arxiv-2410.00530».isViscositySupersolution_iff_isRealSupersolution`,
  `Papers.«arxiv-2410.00530».isViscositySolution_iff_isRealSolution`: equivalence of viscosity and
  pointwise notions (Lemmas 4.2–4.3 and Theorem 4.4).
- `Papers.«arxiv-2410.00530».isGreatest_subsolution_le_laxOleinikInfty`,
  `Papers.«arxiv-2410.00530».laxOleinikInfty_eq_sSup_subsolutions`,
  `Papers.«arxiv-2410.00530».isGreatest_solution_le_laxOleinikInfty`,
  `Papers.«arxiv-2410.00530».laxOleinikInfty_eq_sSup_solutions`: envelope characterization of `T^∞`
  (Theorem 4.5).
- `Papers.«arxiv-2410.00530».IsPerronSolution`, `Papers.«arxiv-2410.00530».perronSolution`,
  `Papers.«arxiv-2410.00530».isPerronSolution_laxOleinikInfty_div`,
  `Papers.«arxiv-2410.00530».isPerronSolution_perronSolution_of_pos`,
  `Papers.«arxiv-2410.00530».isPerronSolution_seriesSolution`,
  `Papers.«arxiv-2410.00530».isPerronSolution_perronSolution_zero`: Perron solutions and their
  explicit formulas and subsolution-domination properties (Corollary 4.7).

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 3.3 (`\label{sec: uni}`): combined existence-and-uniqueness statements of Proposition
  `\label{prop.CP.compact}` (ii) and Corollary `\label{cor: uniqueness lambda}`.
- Section 4 (`\label{sec: viscosity}`): Definition `\label{def.VIS.solu}`, Lemma
  `\label{lem.eqi-sub}`, Lemma 4.3 (lines 1148–1151), Theorem `\label{thm.visco.solu}`, Theorem
  `\label{thm: T characterization}`, Perron solution definition (lines 1213–1216), and Corollary
  `\label{cor: Perron}`.

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section DiscountedExistenceUniqueness

variable {X : Type*} [MetricSpace X]

/-! ### Combined existence, uniqueness, and regularity for `lam > 0` -/

private lemma isBounded_range_of_isRealSubsolution {lam : ℝ} (hlam : 0 < lam) {ℓ u : X → ℝ}
    (hℓ_bdd : BddAbove (range ℓ)) (hu : IsRealSubsolution lam ℓ u) :
    Bornology.IsBounded (range u) := by
  obtain ⟨B, hB⟩ := bddAbove_of_isRealSubsolution hlam hℓ_bdd hu
  refine (Metric.isBounded_Icc 0 B).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨hu.nonneg x, hB (mem_range_self x)⟩

/-- On a compact metric space, for `0 < lam` and bounded-above lower semicontinuous `ℓ : X → ℝ`
with `IsGLB (range ℓ) 0`, the discounted global Eikonal equation admits a unique real-valued
solution, and every solution is bounded and globally Lipschitz. -/
theorem existsUnique_isRealSolution_compact [CompactSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hℓ_bdd : BddAbove (range ℓ)) :
    (∃! u : X → ℝ, IsRealSolution lam ℓ u) ∧
      ∀ u : X → ℝ, IsRealSolution lam ℓ u →
        Bornology.IsBounded (range u) ∧ BddAbove (range u) ∧ ∃ K : ℝ≥0, LipschitzWith K u := by
  obtain ⟨u, hu⟩ := exists_isRealSolution_of_pos hlam hℓ_lsc hℓ_glb
  refine ⟨⟨u, hu, fun v hv ↦ isRealSolution_eq_of_isRealSolution_compact hlam hℓ_bdd hv hu⟩,
    fun v hv ↦ ?_⟩
  have hv_sub := (isRealSolution_iff.1 hv).1
  exact ⟨isBounded_range_of_isRealSubsolution hlam hℓ_bdd hv_sub,
    bddAbove_of_isRealSubsolution hlam hℓ_bdd hv_sub,
    lipschitz_of_isRealSubsolution hℓ_bdd hv_sub⟩

/-- On a complete metric space, for `0 < lam` and bounded-above lower semicontinuous `ℓ : X → ℝ`
with `IsGLB (range ℓ) 0`, the discounted global Eikonal equation admits a unique real-valued
solution, and every solution is bounded and globally Lipschitz. -/
theorem existsUnique_isRealSolution_complete [CompleteSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hℓ_bdd : BddAbove (range ℓ)) :
    (∃! u : X → ℝ, IsRealSolution lam ℓ u) ∧
      ∀ u : X → ℝ, IsRealSolution lam ℓ u →
        Bornology.IsBounded (range u) ∧ BddAbove (range u) ∧ ∃ K : ℝ≥0, LipschitzWith K u := by
  obtain ⟨u, hu⟩ := exists_isRealSolution_of_pos hlam hℓ_lsc hℓ_glb
  refine ⟨⟨u, hu, fun v hv ↦ isRealSolution_eq_of_isRealSolution_complete hlam hℓ_bdd hv hu⟩,
    fun v hv ↦ ?_⟩
  have hv_sub := (isRealSolution_iff.1 hv).1
  exact ⟨isBounded_range_of_isRealSubsolution hlam hℓ_bdd hv_sub,
    bddAbove_of_isRealSubsolution hlam hℓ_bdd hv_sub,
    lipschitz_of_isRealSubsolution hℓ_bdd hv_sub⟩

/-- On a complete metric space, for `0 < lam` and bounded-above lower semicontinuous `ℓ : X → ℝ`
with `IsGLB (range ℓ) 0`, the discounted global Eikonal equation admits a unique `[0, +∞]`-valued
solution. -/
theorem existsUnique_isSolution_complete [CompleteSpace X] {lam : ℝ} (hlam : 0 < lam)
    {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0)
    (hℓ_bdd : BddAbove (range ℓ)) :
    ∃! u : X → ℝ≥0∞, IsSolution lam ℓ u := by
  obtain ⟨u, hu⟩ := exists_isSolution_of_pos hlam hℓ_lsc hℓ_glb
  exact ⟨u, hu, fun v hv ↦ isSolution_eq_of_isSolution_complete hlam hℓ_bdd hv hu⟩

end DiscountedExistenceUniqueness

section ViscositySolutions

variable {X : Type*} [MetricSpace X]

/-! ### Viscosity subsolutions, supersolutions, and solutions -/

/-- Global-slope viscosity subsolution of `lam * u + G[u] = ℓ`: `IsGLB (range u) 0`, and for every
`x : X` and test function `φ : X → ℝ` touching `u` from above at `x` (`u ≤ φ` and `φ x - u x = 0`)
with finite global slope `G[φ](x) < ⊤`, one has
`ENNReal.ofReal (lam * u x) + G[φ](x) ≤ ENNReal.ofReal (ℓ x)`. -/
def IsViscositySubsolution (lam : ℝ) (ℓ u : X → ℝ) : Prop :=
  IsGLB (range u) 0 ∧
    ∀ (x : X) (φ : X → ℝ), u ≤ φ → φ x - u x = 0 →
      globalSlope (fun y ↦ (φ y : EReal)) x < ⊤ →
      ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (φ y : EReal)) x ≤ ENNReal.ofReal (ℓ x)

theorem isViscositySubsolution_def (lam : ℝ) (ℓ u : X → ℝ) :
    IsViscositySubsolution lam ℓ u = (IsGLB (range u) 0 ∧
      ∀ (x : X) (φ : X → ℝ), u ≤ φ → φ x - u x = 0 →
        globalSlope (fun y ↦ (φ y : EReal)) x < ⊤ →
        ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (φ y : EReal)) x ≤
          ENNReal.ofReal (ℓ x)) := by rfl

@[simp, grind =]
theorem isViscositySubsolution_iff {lam : ℝ} {ℓ u : X → ℝ} :
    IsViscositySubsolution lam ℓ u ↔ IsGLB (range u) 0 ∧
      ∀ (x : X) (φ : X → ℝ), u ≤ φ → φ x - u x = 0 →
        globalSlope (fun y ↦ (φ y : EReal)) x < ⊤ →
        ENNReal.ofReal (lam * u x) + globalSlope (fun y ↦ (φ y : EReal)) x ≤
          ENNReal.ofReal (ℓ x) := Iff.rfl

/-- Global-slope viscosity supersolution of `lam * v + G[v] = ℓ`: `v` is lower semicontinuous,
`IsGLB (range v) 0`, and for every `x : X` and test function `ψ : X → ℝ` touching `v` from below at
`x` (`ψ ≤ v` and `ψ x - v x = 0`) with finite global slope `G[ψ](x) < ⊤`, one has
`ENNReal.ofReal (ℓ x) ≤ ENNReal.ofReal (lam * v x) + G[ψ](x)`. -/
def IsViscositySupersolution (lam : ℝ) (ℓ v : X → ℝ) : Prop :=
  LowerSemicontinuous v ∧ IsGLB (range v) 0 ∧
    ∀ (x : X) (ψ : X → ℝ), ψ ≤ v → ψ x - v x = 0 →
      globalSlope (fun y ↦ (ψ y : EReal)) x < ⊤ →
      ENNReal.ofReal (ℓ x) ≤ ENNReal.ofReal (lam * v x) + globalSlope (fun y ↦ (ψ y : EReal)) x

theorem isViscositySupersolution_def (lam : ℝ) (ℓ v : X → ℝ) :
    IsViscositySupersolution lam ℓ v = (LowerSemicontinuous v ∧ IsGLB (range v) 0 ∧
      ∀ (x : X) (ψ : X → ℝ), ψ ≤ v → ψ x - v x = 0 →
        globalSlope (fun y ↦ (ψ y : EReal)) x < ⊤ →
        ENNReal.ofReal (ℓ x) ≤
          ENNReal.ofReal (lam * v x) + globalSlope (fun y ↦ (ψ y : EReal)) x) := by rfl

@[simp, grind =]
theorem isViscositySupersolution_iff {lam : ℝ} {ℓ v : X → ℝ} :
    IsViscositySupersolution lam ℓ v ↔ LowerSemicontinuous v ∧ IsGLB (range v) 0 ∧
      ∀ (x : X) (ψ : X → ℝ), ψ ≤ v → ψ x - v x = 0 →
        globalSlope (fun y ↦ (ψ y : EReal)) x < ⊤ →
        ENNReal.ofReal (ℓ x) ≤
          ENNReal.ofReal (lam * v x) + globalSlope (fun y ↦ (ψ y : EReal)) x := Iff.rfl

/-- Global-slope viscosity solution of `lam * u + G[u] = ℓ`: both a viscosity subsolution and a
viscosity supersolution. -/
def IsViscositySolution (lam : ℝ) (ℓ u : X → ℝ) : Prop :=
  IsViscositySubsolution lam ℓ u ∧ IsViscositySupersolution lam ℓ u

theorem isViscositySolution_def (lam : ℝ) (ℓ u : X → ℝ) :
    IsViscositySolution lam ℓ u =
      (IsViscositySubsolution lam ℓ u ∧ IsViscositySupersolution lam ℓ u) := by rfl

@[simp, grind =]
theorem isViscositySolution_iff {lam : ℝ} {ℓ u : X → ℝ} :
    IsViscositySolution lam ℓ u ↔
      IsViscositySubsolution lam ℓ u ∧ IsViscositySupersolution lam ℓ u := Iff.rfl

/-- Real-valued test-inequality characterization of `IsViscositySubsolution` when `0 ≤ lam` and
`0 ≤ ℓ`. -/
theorem isViscositySubsolution_iff_toReal {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) :
    IsViscositySubsolution lam ℓ u ↔ IsGLB (range u) 0 ∧
      ∀ (x : X) (φ : X → ℝ), u ≤ φ → φ x - u x = 0 →
        globalSlope (fun y ↦ (φ y : EReal)) x < ⊤ →
        lam * u x + (globalSlope (fun y ↦ (φ y : EReal)) x).toReal ≤ ℓ x := by
  rw [isViscositySubsolution_iff]
  refine and_congr_right fun hglb ↦ forall_congr' fun x ↦ forall_congr' fun φ ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hfin ↦ ?_
  have hux : 0 ≤ lam * u x := mul_nonneg hlam (hglb.1 (mem_range_self x))
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_add hux ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (hℓ x)]

/-- Real-valued test-inequality characterization of `IsViscositySupersolution` when `0 ≤ lam`. -/
theorem isViscositySupersolution_iff_toReal {lam : ℝ} (hlam : 0 ≤ lam) {ℓ v : X → ℝ} :
    IsViscositySupersolution lam ℓ v ↔ LowerSemicontinuous v ∧ IsGLB (range v) 0 ∧
      ∀ (x : X) (ψ : X → ℝ), ψ ≤ v → ψ x - v x = 0 →
        globalSlope (fun y ↦ (ψ y : EReal)) x < ⊤ →
        ℓ x ≤ lam * v x + (globalSlope (fun y ↦ (ψ y : EReal)) x).toReal := by
  rw [isViscositySupersolution_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hglb ↦
    forall_congr' fun x ↦ forall_congr' fun ψ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun hfin ↦ ?_
  have hvx : 0 ≤ lam * v x := mul_nonneg hlam (hglb.1 (mem_range_self x))
  conv_lhs =>
    rw [← ENNReal.ofReal_toReal hfin.ne, ← ENNReal.ofReal_add hvx ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg hvx ENNReal.toReal_nonneg)]

/-! ### Equivalence of viscosity and pointwise solutions -/

/-- Auxiliary cone-envelope step: if `u` is a viscosity subsolution and
`ENNReal.ofReal κ < G[u](x)` with `0 < κ`, then testing against
`φ(y) = max (u(x) - κ d(x, y)) (u(y))` yields `G[φ](x) = ENNReal.ofReal κ` and
`ENNReal.ofReal (lam * u x) + ENNReal.ofReal κ ≤ ENNReal.ofReal (ℓ x)`. -/
private lemma viscositySubsolution_step_of_lt_globalSlope {lam : ℝ} {ℓ u : X → ℝ}
    (hu : IsViscositySubsolution lam ℓ u) {x : X} {κ : ℝ} (hκ : 0 < κ)
    (hlt : ENNReal.ofReal κ < globalSlope (fun y ↦ (u y : EReal)) x) :
    ENNReal.ofReal (lam * u x) + ENNReal.ofReal κ ≤ ENNReal.ofReal (ℓ x) := by
  obtain ⟨_, hvis⟩ := isViscositySubsolution_iff.1 hu
  have hnot_le : ¬ globalSlope (fun y ↦ (u y : EReal)) x ≤ ENNReal.ofReal κ := not_le_of_gt hlt
  rw [globalSlope_coe_le_iff hκ.le] at hnot_le
  push Not at hnot_le
  obtain ⟨y₀, hy₀⟩ := hnot_le
  have hy₀_ne : y₀ ≠ x := fun heq ↦ by rw [heq, dist_self, mul_zero, sub_self] at hy₀; linarith
  let φ : X → ℝ := fun y ↦ max (u x - κ * dist x y) (u y)
  have hle_φ : u ≤ φ := fun y ↦ le_max_right _ _
  have hφ_x : φ x - u x = 0 := by simp [φ]
  have hsl_le : globalSlope (fun y ↦ (φ y : EReal)) x ≤ ENNReal.ofReal κ := by
    rw [globalSlope_coe_le_iff hκ.le]; intro y
    have h1 : φ x = u x := by simp [φ]
    have h2 : u x - κ * dist x y ≤ φ y := le_max_left _ _
    linarith
  have hsl_ge : ENNReal.ofReal κ ≤ globalSlope (fun y ↦ (φ y : EReal)) x := by
    have hd_pos : 0 < dist x y₀ := dist_pos.2 hy₀_ne.symm
    have hφ_y₀ : φ y₀ = u x - κ * dist x y₀ := max_eq_left (by linarith)
    have hφ_x_eq : φ x = u x := by simp [φ]
    have hquot : (φ x - φ y₀) / dist x y₀ = κ := by
      rw [hφ_x_eq, hφ_y₀]; field_simp [hd_pos.ne']; ring
    have hdiv := div_edist_le_globalSlope (fun y ↦ (φ y : EReal)) hy₀_ne
    rwa [← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
      ← ENNReal.ofReal_div_of_pos hd_pos, hquot] at hdiv
  have hsl_eq : globalSlope (fun y ↦ (φ y : EReal)) x = ENNReal.ofReal κ :=
    le_antisymm hsl_le hsl_ge
  have hfin : globalSlope (fun y ↦ (φ y : EReal)) x < ⊤ :=
    hsl_eq ▸ ENNReal.ofReal_lt_top
  exact hsl_eq ▸ hvis x φ hle_φ hφ_x hfin

/-- A function `u : X → ℝ` is a viscosity subsolution of `lam * u + G[u] = ℓ` if and only if it is
a pointwise real-valued subsolution. -/
theorem isViscositySubsolution_iff_isRealSubsolution {lam : ℝ} {ℓ u : X → ℝ} :
    IsViscositySubsolution lam ℓ u ↔ IsRealSubsolution lam ℓ u := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain ⟨hglb, _⟩ := isViscositySubsolution_iff.1 hu
    refine isRealSubsolution_iff.2 ⟨hglb, fun x ↦ ?_⟩
    set G := globalSlope (fun y ↦ (u y : EReal)) x
    rcases eq_or_ne G 0 with hG0 | hG_pos
    · have hmin : ∀ y, u x ≤ u y := globalSlope_coe_eq_zero_iff.1 hG0
      have hux0 : u x = 0 :=
        le_antisymm (hglb.2 (by rintro _ ⟨y, rfl⟩; exact hmin y)) (hglb.1 (mem_range_self x))
      simp [hG0, hux0]
    · have hG_ne_top : G ≠ ⊤ := by
        intro htop
        let κ : ℝ := max (ℓ x) 0 + 1
        have hκ : 0 < κ := by positivity
        have hstep := viscositySubsolution_step_of_lt_globalSlope hu hκ
          (htop ▸ ENNReal.ofReal_lt_top)
        have hle_κ : ENNReal.ofReal κ ≤ ENNReal.ofReal (max (ℓ x) 0) :=
          (le_add_self.trans hstep).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        have hreal := (ENNReal.ofReal_le_ofReal_iff (le_max_right (ℓ x) 0)).1 hle_κ
        dsimp [κ] at hreal; linarith
      set g : ℝ := G.toReal
      have hg_pos : 0 < g := ENNReal.toReal_pos hG_pos hG_ne_top
      let a : ℝ := max (lam * u x) 0
      let b : ℝ := max (ℓ x) 0
      have ha_eq : ENNReal.ofReal (lam * u x) = ENNReal.ofReal a := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      have hb_eq : ENNReal.ofReal (ℓ x) = ENNReal.ofReal b := by
        rw [ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le]
      rw [← ENNReal.ofReal_toReal hG_ne_top, ha_eq, hb_eq,
        ← ENNReal.ofReal_add (le_max_right _ _) hg_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      by_contra! hlt
      let ε : ℝ := min ((a + g - b) / 2) (g / 2)
      have hε_pos : 0 < ε := lt_min (by linarith) (half_pos hg_pos)
      have hε_lt : ε < g := (min_le_right _ _).trans_lt (half_lt_self hg_pos)
      have hκ_pos : 0 < g - ε := sub_pos.2 hε_lt
      have hlt_G : ENNReal.ofReal (g - ε) < globalSlope (fun y ↦ (u y : EReal)) x := by
        change ENNReal.ofReal (g - ε) < G
        rw [← ENNReal.ofReal_toReal hG_ne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hg_pos).2 (by linarith)
      have hst := viscositySubsolution_step_of_lt_globalSlope hu hκ_pos hlt_G
      rw [ha_eq, hb_eq, ← ENNReal.ofReal_add (le_max_right _ _) hκ_pos.le] at hst
      have hreal := (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1 hst
      have hε_le : ε ≤ (a + g - b) / 2 := min_le_left _ _
      linarith
  · obtain ⟨hglb, hineq⟩ := isRealSubsolution_iff.1 hu
    refine isViscositySubsolution_iff.2 ⟨hglb, fun x φ hle hφx _ ↦ ?_⟩
    have hsl : globalSlope (fun y ↦ (φ y : EReal)) x ≤
        globalSlope (fun y ↦ (u y : EReal)) x :=
      globalSlope_le_of_eq_and_le (fun y ↦ EReal.coe_le_coe_iff.2 (hle y))
        (EReal.coe_eq_coe_iff.2 (sub_eq_zero.1 hφx).symm)
    exact (add_le_add le_rfl hsl).trans (hineq x)

/-- A function `v : X → ℝ` is a viscosity supersolution of `lam * v + G[v] = ℓ` if and only if it
is a pointwise real-valued supersolution. -/
theorem isViscositySupersolution_iff_isRealSupersolution {lam : ℝ} {ℓ v : X → ℝ} :
    IsViscositySupersolution lam ℓ v ↔ IsRealSupersolution lam ℓ v := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · obtain ⟨hlsc, hglb, hvis⟩ := isViscositySupersolution_iff.1 hv
    refine isRealSupersolution_iff.2 ⟨hlsc, hglb, fun x ↦ ?_⟩
    by_cases htop : globalSlope (fun y ↦ (v y : EReal)) x = ⊤
    · rw [htop, add_top]; exact le_top
    · exact hvis x v le_rfl (sub_self _) (lt_top_iff_ne_top.2 htop)
  · obtain ⟨hlsc, hglb, hineq⟩ := isRealSupersolution_iff.1 hv
    refine isViscositySupersolution_iff.2 ⟨hlsc, hglb, fun x ψ hle hψx _ ↦ ?_⟩
    have hsl : globalSlope (fun y ↦ (v y : EReal)) x ≤
        globalSlope (fun y ↦ (ψ y : EReal)) x :=
      globalSlope_le_of_eq_and_le (fun y ↦ EReal.coe_le_coe_iff.2 (hle y))
        (EReal.coe_eq_coe_iff.2 (sub_eq_zero.1 hψx))
    exact (hineq x).trans (add_le_add le_rfl hsl)

/-- A function `u : X → ℝ` is a viscosity solution of `lam * u + G[u] = ℓ` if and only if it is a
pointwise real-valued solution. -/
theorem isViscositySolution_iff_isRealSolution {lam : ℝ} {ℓ u : X → ℝ} :
    IsViscositySolution lam ℓ u ↔ IsRealSolution lam ℓ u := by
  rw [isViscositySolution_iff, isRealSolution_iff, isViscositySubsolution_iff_isRealSubsolution,
    isViscositySupersolution_iff_isRealSupersolution]

end ViscositySolutions

section LaxOleinikEnvelope

variable {X : Type*} [MetricSpace X]

/-! ### Envelope characterization of the asymptotic Lax–Oleinik operator -/

/-- For `0 ≤ lam`, nonnegative `ℓ`, and `u : X → ℝ` with `IsGLB (range u) 0`,
`laxOleinikInfty lam ℓ u` is the greatest real-valued subsolution of `lam * v + G[v] = ℓ`
dominated by `u`. -/
theorem isGreatest_subsolution_le_laxOleinikInfty {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsGLB (range u) 0) :
    IsGreatest {v : X → ℝ | IsRealSubsolution lam ℓ v ∧ v ≤ u} (laxOleinikInfty lam ℓ u) :=
  ⟨⟨isRealSubsolution_laxOleinikInfty_of_isGLB hlam hℓ hu,
      laxOleinikInfty_le_self lam ℓ (fun x ↦ hu.1 (mem_range_self x))⟩,
    fun _ hv ↦ le_laxOleinikInfty_of_isRealSubsolution_of_le hlam hℓ hv.1 hv.2⟩

/-- For `0 ≤ lam`, nonnegative `ℓ`, and `u : X → ℝ` with `IsGLB (range u) 0`,
`laxOleinikInfty lam ℓ u x` is the greatest value at `x` among real-valued subsolutions `v ≤ u`. -/
theorem isGreatest_eval_subsolution_le_laxOleinikInfty {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsGLB (range u) 0) (x : X) :
    IsGreatest ((fun v : X → ℝ ↦ v x) '' {v | IsRealSubsolution lam ℓ v ∧ v ≤ u})
      (laxOleinikInfty lam ℓ u x) := by
  have hG := isGreatest_subsolution_le_laxOleinikInfty hlam hℓ hu
  exact ⟨⟨laxOleinikInfty lam ℓ u, hG.1, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hG.2 hv x⟩

/-- For `0 ≤ lam`, nonnegative `ℓ`, and `u : X → ℝ` with `IsGLB (range u) 0`,
`laxOleinikInfty lam ℓ u x` equals the supremum of `v x` over all real-valued subsolutions `v ≤ u`
(a nonempty set bounded above by `u x`). -/
theorem laxOleinikInfty_eq_sSup_subsolutions {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsGLB (range u) 0) (x : X) :
    laxOleinikInfty lam ℓ u x =
      sSup ((fun v : X → ℝ ↦ v x) '' {v | IsRealSubsolution lam ℓ v ∧ v ≤ u}) :=
  (isGreatest_eval_subsolution_le_laxOleinikInfty hlam hℓ hu x).csSup_eq.symm

/-- For `0 ≤ lam`, lower semicontinuous nonnegative `ℓ`, and a real-valued supersolution `u`,
`laxOleinikInfty lam ℓ u` is the greatest real-valued solution of `lam * v + G[v] = ℓ` dominated by
`u`. -/
theorem isGreatest_solution_le_laxOleinikInfty {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsRealSupersolution lam ℓ u) :
    IsGreatest {v : X → ℝ | IsRealSolution lam ℓ v ∧ v ≤ u} (laxOleinikInfty lam ℓ u) := by
  have hu_glb := (isRealSupersolution_iff.1 hu).2.1
  exact ⟨⟨isRealSolution_laxOleinikInfty_of_isRealSupersolution hlam hℓ_lsc hℓ hu,
      laxOleinikInfty_le_self lam ℓ (fun x ↦ hu_glb.1 (mem_range_self x))⟩,
    fun _ hv ↦ le_laxOleinikInfty_of_isRealSubsolution_of_le hlam hℓ
      (isRealSolution_iff.1 hv.1).1 hv.2⟩

/-- For `0 ≤ lam`, lower semicontinuous nonnegative `ℓ`, and a real-valued supersolution `u`,
`laxOleinikInfty lam ℓ u x` is the greatest value at `x` among real-valued solutions `v ≤ u`. -/
theorem isGreatest_eval_solution_le_laxOleinikInfty {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsRealSupersolution lam ℓ u)
    (x : X) :
    IsGreatest ((fun v : X → ℝ ↦ v x) '' {v | IsRealSolution lam ℓ v ∧ v ≤ u})
      (laxOleinikInfty lam ℓ u x) := by
  have hG := isGreatest_solution_le_laxOleinikInfty hlam hℓ_lsc hℓ hu
  exact ⟨⟨laxOleinikInfty lam ℓ u, hG.1, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hG.2 hv x⟩

/-- For `0 ≤ lam`, lower semicontinuous nonnegative `ℓ`, and a real-valued supersolution `u`,
`laxOleinikInfty lam ℓ u x` equals the supremum of `v x` over all real-valued solutions `v ≤ u`. -/
theorem laxOleinikInfty_eq_sSup_solutions {lam : ℝ} (hlam : 0 ≤ lam) {ℓ u : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hu : IsRealSupersolution lam ℓ u)
    (x : X) :
    laxOleinikInfty lam ℓ u x =
      sSup ((fun v : X → ℝ ↦ v x) '' {v | IsRealSolution lam ℓ v ∧ v ≤ u}) :=
  (isGreatest_eval_solution_le_laxOleinikInfty hlam hℓ_lsc hℓ hu x).csSup_eq.symm

/-- For `0 ≤ lam`, lower semicontinuous nonnegative `ℓ`, and a `[0, +∞]`-valued supersolution `u`,
`laxOleinikInftyENN lam ℓ u` is the greatest `[0, +∞]`-valued solution dominated by `u`. -/
theorem isGreatest_solution_le_laxOleinikInftyENN {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞}
    (hu : IsSupersolution lam ℓ u) :
    IsGreatest {v : X → ℝ≥0∞ | IsSolution lam ℓ v ∧ v ≤ u} (laxOleinikInftyENN lam ℓ u) :=
  ⟨⟨isSolution_laxOleinikInftyENN_of_isSupersolution hlam hℓ_lsc hℓ hu,
      laxOleinikInftyENN_le_self lam ℓ u⟩,
    fun _ hv ↦ le_laxOleinikInftyENN_of_isSubsolution_of_le hlam hℓ
      (isSolution_iff.1 hv.1).1 hv.2⟩

/-- Real-valued envelope characterization of `x ↦ (laxOleinikInftyENN lam ℓ u x).toReal` for an
`[0, +∞]`-valued supersolution `u : X → ℝ≥0∞`. -/
theorem toReal_laxOleinikInftyENN_eq_sSup_solutions {lam : ℝ} (hlam : 0 ≤ lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) {u : X → ℝ≥0∞}
    (hu : IsSupersolution lam ℓ u) (x : X) :
    (laxOleinikInftyENN lam ℓ u x).toReal =
      sSup ((fun v : X → ℝ ↦ v x) ''
        {v | IsRealSolution lam ℓ v ∧ ∀ y, ENNReal.ofReal (v y) ≤ u y}) := by
  let w : X → ℝ := fun z ↦ (laxOleinikInftyENN lam ℓ u z).toReal
  have hsol_enn := isSolution_laxOleinikInftyENN_of_isSupersolution hlam hℓ_lsc hℓ hu
  have hfin : ∀ z, laxOleinikInftyENN lam ℓ u z ≠ ⊤ := (isSolution_iff.1 hsol_enn).1.ne_top
  have hw_sol : IsRealSolution lam ℓ w :=
    isRealSolution_toReal_laxOleinikInftyENN_of_isSupersolution hlam hℓ_lsc hℓ hu
  have hw_le (y : X) : ENNReal.ofReal (w y) ≤ u y :=
    (ENNReal.ofReal_toReal (hfin y)).trans_le (laxOleinikInftyENN_le_self lam ℓ u y)
  have hG : IsGreatest ((fun v : X → ℝ ↦ v x) ''
      {v | IsRealSolution lam ℓ v ∧ ∀ y, ENNReal.ofReal (v y) ≤ u y}) (w x) := by
    refine ⟨⟨w, ⟨hw_sol, hw_le⟩, rfl⟩, ?_⟩
    rintro _ ⟨v, ⟨hv_sol, hv_le⟩, rfl⟩
    have hv_sub := (isSubsolution_ofReal_iff hlam (isRealSolution_iff.1 hv_sol).1.nonneg).2
      (isRealSolution_iff.1 hv_sol).1
    have hle := le_laxOleinikInftyENN_of_isSubsolution_of_le hlam hℓ hv_sub hv_le x
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
      (hle.trans_eq (ENNReal.ofReal_toReal (hfin x)).symm)
  exact hG.csSup_eq.symm

end LaxOleinikEnvelope

section PerronMethod

variable {X : Type*} [MetricSpace X]

/-! ### Perron solutions and subsolution domination -/

/-- Perron (pointwise maximal) real-valued solution of `lam * u + G[u] = ℓ`: `u` satisfies
`IsRealSolution lam ℓ u` and pointwise dominates every real-valued solution `v`. -/
def IsPerronSolution (lam : ℝ) (ℓ u : X → ℝ) : Prop :=
  IsRealSolution lam ℓ u ∧ ∀ v : X → ℝ, IsRealSolution lam ℓ v → v ≤ u

theorem isPerronSolution_def (lam : ℝ) (ℓ u : X → ℝ) :
    IsPerronSolution lam ℓ u =
      (IsRealSolution lam ℓ u ∧ ∀ v : X → ℝ, IsRealSolution lam ℓ v → v ≤ u) := by rfl

@[simp, grind =]
theorem isPerronSolution_iff {lam : ℝ} {ℓ u : X → ℝ} :
    IsPerronSolution lam ℓ u ↔
      IsRealSolution lam ℓ u ∧ ∀ v : X → ℝ, IsRealSolution lam ℓ v → v ≤ u := Iff.rfl

theorem IsPerronSolution.isRealSolution {lam : ℝ} {ℓ u : X → ℝ} (hu : IsPerronSolution lam ℓ u) :
    IsRealSolution lam ℓ u := hu.1

theorem IsPerronSolution.isRealSubsolution {lam : ℝ} {ℓ u : X → ℝ}
    (hu : IsPerronSolution lam ℓ u) : IsRealSubsolution lam ℓ u :=
  (isRealSolution_iff.1 hu.1).1

theorem IsPerronSolution.isRealSupersolution {lam : ℝ} {ℓ u : X → ℝ}
    (hu : IsPerronSolution lam ℓ u) : IsRealSupersolution lam ℓ u :=
  (isRealSolution_iff.1 hu.1).2

theorem IsPerronSolution.nonneg {lam : ℝ} {ℓ u : X → ℝ} (hu : IsPerronSolution lam ℓ u) (x : X) :
    0 ≤ u x := hu.isRealSubsolution.nonneg x

theorem IsPerronSolution.le_of_isRealSolution {lam : ℝ} {ℓ u v : X → ℝ}
    (hu : IsPerronSolution lam ℓ u) (hv : IsRealSolution lam ℓ v) : v ≤ u :=
  hu.2 v hv

/-- Any two Perron solutions of `lam * u + G[u] = ℓ` coincide. -/
theorem IsPerronSolution.unique {lam : ℝ} {ℓ u₁ u₂ : X → ℝ} (hu₁ : IsPerronSolution lam ℓ u₁)
    (hu₂ : IsPerronSolution lam ℓ u₂) : u₁ = u₂ :=
  le_antisymm (hu₂.2 u₁ hu₁.1) (hu₁.2 u₂ hu₂.1)

/-- Pointwise `sSup` representation of any Perron solution `u` as the supremum of all real-valued
solutions of `lam * v + G[v] = ℓ`. -/
theorem IsPerronSolution.eq_sSup_solutions {lam : ℝ} {ℓ u : X → ℝ}
    (hu : IsPerronSolution lam ℓ u) (x : X) :
    u x = sSup ((fun v : X → ℝ ↦ v x) '' {v | IsRealSolution lam ℓ v}) := by
  have hG : IsGreatest ((fun v : X → ℝ ↦ v x) '' {v | IsRealSolution lam ℓ v}) (u x) :=
    ⟨⟨u, hu.1, rfl⟩, by rintro _ ⟨v, hv, rfl⟩; exact hu.2 v hv x⟩
  exact hG.csSup_eq.symm

/-- Canonical Perron solution candidate for `lam * u + G[u] = ℓ`:
`laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam)` when `0 < lam`, and `seriesSolution ℓ` otherwise. -/
noncomputable def perronSolution (lam : ℝ) (ℓ : X → ℝ) (x : X) : ℝ :=
  if 0 < lam then laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam) x else seriesSolution ℓ x

theorem perronSolution_def (lam : ℝ) (ℓ : X → ℝ) (x : X) :
    perronSolution lam ℓ x =
      if 0 < lam then laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam) x else seriesSolution ℓ x := by rfl

theorem perronSolution_of_pos {lam : ℝ} (hlam : 0 < lam) (ℓ : X → ℝ) (x : X) :
    perronSolution lam ℓ x = laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam) x := by
  rw [perronSolution_def, ite_eq_left hlam]

theorem perronSolution_eq_of_pos {lam : ℝ} (hlam : 0 < lam) (ℓ : X → ℝ) :
    perronSolution lam ℓ = laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam) :=
  funext (perronSolution_of_pos hlam ℓ)

theorem perronSolution_of_nonpos {lam : ℝ} (hlam : lam ≤ 0) (ℓ : X → ℝ) (x : X) :
    perronSolution lam ℓ x = seriesSolution ℓ x := by
  rw [perronSolution_def, ite_eq_right (not_lt_of_ge hlam)]

@[simp]
theorem perronSolution_zero (ℓ : X → ℝ) (x : X) :
    perronSolution 0 ℓ x = seriesSolution ℓ x :=
  perronSolution_of_nonpos le_rfl ℓ x

theorem perronSolution_eq_zero_lam (ℓ : X → ℝ) :
    perronSolution 0 ℓ = seriesSolution ℓ :=
  funext (perronSolution_zero ℓ)

theorem perronSolution_nonneg (lam : ℝ) (ℓ : X → ℝ) (x : X) : 0 ≤ perronSolution lam ℓ x := by
  rw [perronSolution_def]
  split_ifs
  · exact laxOleinikInfty_nonneg lam ℓ _ x
  · exact seriesSolution_nonneg ℓ x

/-- For `0 < lam` and nonnegative `ℓ`, `laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam)` pointwise
dominates every real-valued subsolution of `lam * v + G[v] = ℓ`. -/
theorem le_laxOleinikInfty_div_of_isRealSubsolution {lam : ℝ} (hlam : 0 < lam) {ℓ v : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hv : IsRealSubsolution lam ℓ v) :
    v ≤ laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam) :=
  le_laxOleinikInfty_of_isRealSubsolution_of_le hlam.le hℓ hv
    (le_div_of_isRealSubsolution hlam hℓ hv)

/-- For `0 < lam`, lower semicontinuous `ℓ : X → ℝ`, and `IsGLB (range ℓ) 0`,
`laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam)` is the Perron solution of `lam * u + G[u] = ℓ`. -/
theorem isPerronSolution_laxOleinikInfty_div {lam : ℝ} (hlam : 0 < lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    IsPerronSolution lam ℓ (laxOleinikInfty lam ℓ (fun y ↦ ℓ y / lam)) := by
  have hℓ0 : ∀ x, 0 ≤ ℓ x := fun x ↦ hℓ_glb.1 (mem_range_self x)
  exact ⟨isRealSolution_laxOleinikInfty_of_isRealSupersolution hlam.le hℓ_lsc hℓ0
      (isRealSupersolution_div_lam hlam hℓ_lsc hℓ_glb),
    fun _ hv ↦ le_laxOleinikInfty_div_of_isRealSubsolution hlam hℓ0 (isRealSolution_iff.1 hv).1⟩

/-- For `0 < lam`, lower semicontinuous `ℓ : X → ℝ`, and `IsGLB (range ℓ) 0`,
`perronSolution lam ℓ` is the Perron solution of `lam * u + G[u] = ℓ`. -/
theorem isPerronSolution_perronSolution_of_pos {lam : ℝ} (hlam : 0 < lam) {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) :
    IsPerronSolution lam ℓ (perronSolution lam ℓ) := by
  rw [perronSolution_eq_of_pos hlam]
  exact isPerronSolution_laxOleinikInfty_div hlam hℓ_lsc hℓ_glb

/-- For `0 < lam` and nonnegative `ℓ`, `perronSolution lam ℓ` dominates every subsolution. -/
theorem le_perronSolution_of_isRealSubsolution_of_pos {lam : ℝ} (hlam : 0 < lam) {ℓ v : X → ℝ}
    (hℓ : ∀ x, 0 ≤ ℓ x) (hv : IsRealSubsolution lam ℓ v) :
    v ≤ perronSolution lam ℓ := by
  rw [perronSolution_eq_of_pos hlam]
  exact le_laxOleinikInfty_div_of_isRealSubsolution hlam hℓ hv

/-- For `0 < lam`, lower semicontinuous `ℓ`, and `IsGLB (range ℓ) 0`, any Perron solution `u` of
`lam * u + G[u] = ℓ` dominates every real-valued subsolution. -/
theorem IsPerronSolution.le_of_isRealSubsolution_of_pos {lam : ℝ} (hlam : 0 < lam) {ℓ u v : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ_glb : IsGLB (range ℓ) 0) (hu : IsPerronSolution lam ℓ u)
    (hv : IsRealSubsolution lam ℓ v) : v ≤ u := by
  rw [hu.unique (isPerronSolution_perronSolution_of_pos hlam hℓ_lsc hℓ_glb)]
  exact le_perronSolution_of_isRealSubsolution_of_pos hlam (fun x ↦ hℓ_glb.1 (mem_range_self x)) hv

/-- For lower semicontinuous nonnegative `ℓ : X → ℝ` satisfying `HasCriticalDecaySeq ℓ`,
`seriesSolution ℓ` is the Perron solution of the undiscounted global Eikonal equation `G[u] = ℓ`. -/
theorem isPerronSolution_seriesSolution {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    IsPerronSolution 0 ℓ (seriesSolution ℓ) :=
  ⟨isRealSolution_zero_seriesSolution hℓ_lsc hℓ hH,
    fun _ hv ↦ le_seriesSolution_of_isRealSubsolution hℓ hH (isRealSolution_iff.1 hv).1⟩

/-- For lower semicontinuous nonnegative `ℓ : X → ℝ` satisfying `HasCriticalDecaySeq ℓ`,
`perronSolution 0 ℓ` is the Perron solution of the undiscounted global Eikonal equation
`G[u] = ℓ`. -/
theorem isPerronSolution_perronSolution_zero {ℓ : X → ℝ} (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ) :
    IsPerronSolution 0 ℓ (perronSolution 0 ℓ) := by
  rw [perronSolution_eq_zero_lam]
  exact isPerronSolution_seriesSolution hℓ_lsc hℓ hH

/-- For nonnegative `ℓ : X → ℝ` satisfying `HasCriticalDecaySeq ℓ`, `perronSolution 0 ℓ` dominates
every real-valued subsolution of `G[v] = ℓ`. -/
theorem le_perronSolution_zero_of_isRealSubsolution {ℓ v : X → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x)
    (hH : HasCriticalDecaySeq ℓ) (hv : IsRealSubsolution 0 ℓ v) :
    v ≤ perronSolution 0 ℓ := by
  rw [perronSolution_eq_zero_lam]
  exact le_seriesSolution_of_isRealSubsolution hℓ hH hv

/-- For lower semicontinuous nonnegative `ℓ : X → ℝ` satisfying `HasCriticalDecaySeq ℓ`, any
Perron solution `u` of `G[u] = ℓ` dominates every real-valued subsolution. -/
theorem IsPerronSolution.le_of_isRealSubsolution_zero {ℓ u v : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ) (hℓ : ∀ x, 0 ≤ ℓ x) (hH : HasCriticalDecaySeq ℓ)
    (hu : IsPerronSolution 0 ℓ u) (hv : IsRealSubsolution 0 ℓ v) : v ≤ u := by
  rw [hu.unique (isPerronSolution_perronSolution_zero hℓ_lsc hℓ hH)]
  exact le_perronSolution_zero_of_isRealSubsolution hℓ hH hv

end PerronMethod

end Papers.arxiv_2410_00530
