module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ales Wodecki, Jakub Marecek, Vyacheslav
   Kungurtsev, Pavel Eichler, Georgios Korpas, Philip Intallura, "Spectral Methods for Quantum
   Optimal Control: Artificial Boundary Conditions", arXiv:2403.14436 (v1),
   https://arxiv.org/abs/2403.14436v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import PaperLib.Analysis.PDE.TransparentBoundary.HalfLineODE
public import PaperLib.Analysis.PDE.TransparentBoundary.SchrodingerLaplace
public import Papers.arxiv_2403_14436.ControlSets

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Spatial Partition, Coupled Schrödinger Transmission, and Transparent Boundary Symbol

Formalization of the first part of Section 2.3 (*Formulation of the Problem Using Artificial
Boundary Conditions*) of Wodecki, Marecek, Kungurtsev, Eichler, Korpas, and Intallura, *Spectral
Methods for Quantum Optimal Control: Artificial Boundary Conditions* (`arXiv:2403.14436v1`) under
standard Lean axioms:

1. **Spatial domain decomposition**: `interiorDomain`, `leftExteriorDomain`,
   `rightExteriorDomain`, `exteriorDomain`, and disjointness/partition lemmas.
2. **Coupled interior-exterior Schrödinger transmission problem**: `gluedField`,
   `IsFullLineSchrodinger`, bridge `IsFullLineSchrodingerSol.isFullLineSchrodinger` from Section 2,
   `IsCoupledSchrodingerPair`, and `fullLineSchrodinger_iff_coupledSchrodinger`.
3. **Exterior Laplace ODEs, $L^2$ radiation laws & source sign discrepancy**:
   `HasHalfPlaneSchrodingerBounds`, `rightExterior_laplace_ode_of_coupled`,
   `leftExterior_laplace_ode_of_coupled`, `paperBoundaryLaplace_counterexample`,
   `repairedRightExteriorLaplace_memLp_and_deriv`,
   `repairedLeftExteriorLaplace_memLp_and_deriv`, `rightExterior_radiation_of_coupled`, and
   `leftExterior_radiation_of_coupled`.
4. **Transparent boundary Robin symbol & reduced interior problem**: `tbcBoundarySymbol` and
   `IsReducedInteriorTBC`.

## Main declarations

- `Papers.arxiv_2403_14436.interiorDomain`, `Papers.arxiv_2403_14436.leftExteriorDomain`,
  `Papers.arxiv_2403_14436.rightExteriorDomain`, `Papers.arxiv_2403_14436.exteriorDomain`
- `Papers.arxiv_2403_14436.gluedField`, `Papers.arxiv_2403_14436.IsFullLineSchrodinger`,
  `Papers.arxiv_2403_14436.IsFullLineSchrodingerSol.isFullLineSchrodinger`,
  `Papers.arxiv_2403_14436.IsCoupledSchrodingerPair`,
  `Papers.arxiv_2403_14436.fullLineSchrodinger_iff_coupledSchrodinger`
- `Papers.arxiv_2403_14436.HasHalfPlaneSchrodingerBounds`,
  `Papers.arxiv_2403_14436.rightExterior_laplace_ode_of_coupled`,
  `Papers.arxiv_2403_14436.leftExterior_laplace_ode_of_coupled`,
  `Papers.arxiv_2403_14436.repairedRightExteriorLaplace`,
  `Papers.arxiv_2403_14436.paperWrongRightExteriorLaplace`,
  `Papers.arxiv_2403_14436.paperBoundaryLaplace_counterexample`,
  `Papers.arxiv_2403_14436.repairedRightExteriorLaplace_memLp_and_deriv`,
  `Papers.arxiv_2403_14436.repairedLeftExteriorLaplace`,
  `Papers.arxiv_2403_14436.repairedLeftExteriorLaplace_memLp_and_deriv`,
  `Papers.arxiv_2403_14436.rightExterior_radiation_of_coupled`,
  `Papers.arxiv_2403_14436.leftExterior_radiation_of_coupled`
- `Papers.arxiv_2403_14436.tbcBoundarySymbol`, `Papers.arxiv_2403_14436.IsReducedInteriorTBC`

## Source correspondence

- `main.tex` (`arXiv:2403.14436v1`, Section 2 & Section 2.3):
  - `\label{Schrodinger_auto}`: `IsFullLineSchrodinger`,
    `IsFullLineSchrodingerSol.isFullLineSchrodinger`
  - `\label{split_schrodinger_system}`: `IsCoupledSchrodingerPair`,
    `fullLineSchrodinger_iff_coupledSchrodinger`, `fullLineSchrodinger_iff_coupledSchrodinger_self`
  - `\label{laplace_of_main_eq}`: `rightExterior_laplace_ode_of_coupled`,
    `leftExterior_laplace_ode_of_coupled`
  - `\label{boundary_laplace}` and left/right exterior radiation laws:
    `paperBoundaryLaplace_counterexample`, `repairedRightExteriorLaplace_memLp_and_deriv`,
    `repairedLeftExteriorLaplace_memLp_and_deriv`, `rightExterior_radiation_of_coupled`,
    `leftExterior_radiation_of_coupled`
  - `\label{f_def}` and reduced interior TBC system: `tbcBoundarySymbol`,
    `tbcBoundarySymbol_def`, `IsReducedInteriorTBC`, `isReducedInteriorTBC_iff`

## Formalization Notes

- In `main.tex` (`arXiv:2403.14436v1`), eq. writes $\widehat{w}(x, s) = e^{\sqrt{-is + V_r}(x -
  x_r)}
  \widehat{v}(x_r, s)$ on $\Omega_r = (x_r, \infty)$ with a positive exponent sign, omitting the
  minus sign required by $\widehat{w}(\cdot, s) \in L^2(\Omega_r)$ and used in the subsequent
  derivative formula and in eq.. Formalized in
  `paperBoundaryLaplace_counterexample` and `repairedRightExteriorLaplace_memLp_and_deriv`.
-/

public section

namespace Papers.arxiv_2403_14436

open Complex Filter MeasureTheory Set Topology

/-! ### 1. Spatial Domain Decomposition -/

/-- Bounded interior spatial domain $\Omega_{\mathrm{in}} = (x_l, x_r)$. -/
def interiorDomain (x_l x_r : ℝ) : Set ℝ := Set.Ioo x_l x_r

/-- Left exterior spatial half-line $\Omega_l = (-\infty, x_l)$. -/
def leftExteriorDomain (x_l : ℝ) : Set ℝ := Set.Iio x_l

/-- Right exterior spatial half-line $\Omega_r = (x_r, \infty)$. -/
def rightExteriorDomain (x_r : ℝ) : Set ℝ := Set.Ioi x_r

/-- Unbounded exterior spatial domain
$\Omega_{\mathrm{out}} = (-\infty, x_l) \cup (x_r, \infty)$. -/
def exteriorDomain (x_l x_r : ℝ) : Set ℝ := leftExteriorDomain x_l ∪ rightExteriorDomain x_r

/-- Definitional unfolding of `interiorDomain`. -/
lemma interiorDomain_def (x_l x_r : ℝ) : interiorDomain x_l x_r = Set.Ioo x_l x_r := by rfl

/-- Definitional unfolding of `leftExteriorDomain`. -/
lemma leftExteriorDomain_def (x_l : ℝ) : leftExteriorDomain x_l = Set.Iio x_l := by rfl

/-- Definitional unfolding of `rightExteriorDomain`. -/
lemma rightExteriorDomain_def (x_r : ℝ) : rightExteriorDomain x_r = Set.Ioi x_r := by rfl

/-- Definitional unfolding of `exteriorDomain`. -/
lemma exteriorDomain_def (x_l x_r : ℝ) :
    exteriorDomain x_l x_r = leftExteriorDomain x_l ∪ rightExteriorDomain x_r := by rfl

@[simp, grind =]
lemma mem_interiorDomain {x_l x_r x : ℝ} :
    x ∈ interiorDomain x_l x_r ↔ x_l < x ∧ x < x_r := Set.mem_Ioo

@[simp, grind =]
lemma mem_leftExteriorDomain {x_l x : ℝ} :
    x ∈ leftExteriorDomain x_l ↔ x < x_l := Set.mem_Iio

@[simp, grind =]
lemma mem_rightExteriorDomain {x_r x : ℝ} :
    x ∈ rightExteriorDomain x_r ↔ x_r < x := Set.mem_Ioi

@[simp, grind =]
lemma mem_exteriorDomain {x_l x_r x : ℝ} :
    x ∈ exteriorDomain x_l x_r ↔ x < x_l ∨ x_r < x := Iff.rfl

/-- `interiorDomain x_l x_r` is open in $\mathbb{R}$. -/
lemma isOpen_interiorDomain (x_l x_r : ℝ) : IsOpen (interiorDomain x_l x_r) := isOpen_Ioo

/-- `leftExteriorDomain x_l` is open in $\mathbb{R}$. -/
lemma isOpen_leftExteriorDomain (x_l : ℝ) : IsOpen (leftExteriorDomain x_l) := isOpen_Iio

/-- `rightExteriorDomain x_r` is open in $\mathbb{R}$. -/
lemma isOpen_rightExteriorDomain (x_r : ℝ) : IsOpen (rightExteriorDomain x_r) := isOpen_Ioi

/-- `exteriorDomain x_l x_r` is open in $\mathbb{R}$. -/
lemma isOpen_exteriorDomain (x_l x_r : ℝ) : IsOpen (exteriorDomain x_l x_r) :=
  isOpen_Iio.union isOpen_Ioi

/-- When $x_l < x_r$, the left and right exterior half-lines are disjoint. -/
lemma disjoint_leftExteriorDomain_rightExteriorDomain {x_l x_r : ℝ} (hxlr : x_l < x_r) :
    Disjoint (leftExteriorDomain x_l) (rightExteriorDomain x_r) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [mem_leftExteriorDomain.mp h1, mem_rightExteriorDomain.mp h2]

/-- The interior domain $(x_l, x_r)$ and left exterior domain $(-\infty, x_l)$ are disjoint. -/
lemma disjoint_interiorDomain_leftExteriorDomain (x_l x_r : ℝ) :
    Disjoint (interiorDomain x_l x_r) (leftExteriorDomain x_l) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [(mem_interiorDomain.mp h1).1, mem_leftExteriorDomain.mp h2]

/-- The interior domain $(x_l, x_r)$ and right exterior domain $(x_r, \infty)$ are disjoint. -/
lemma disjoint_interiorDomain_rightExteriorDomain (x_l x_r : ℝ) :
    Disjoint (interiorDomain x_l x_r) (rightExteriorDomain x_r) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    linarith [(mem_interiorDomain.mp h1).2, mem_rightExteriorDomain.mp h2]

/-- The interior domain $\Omega_{\mathrm{in}}$ and exterior domain $\Omega_{\mathrm{out}}$ are
disjoint. -/
lemma disjoint_interiorDomain_exteriorDomain (x_l x_r : ℝ) :
    Disjoint (interiorDomain x_l x_r) (exteriorDomain x_l x_r) :=
  (disjoint_interiorDomain_leftExteriorDomain x_l x_r).union_right
    (disjoint_interiorDomain_rightExteriorDomain x_l x_r)

/-- The interior domain $\Omega_{\mathrm{in}}$ is disjoint from the interface $\{x_l, x_r\}$. -/
lemma disjoint_interiorDomain_boundary (x_l x_r : ℝ) :
    Disjoint (interiorDomain x_l x_r) ({x_l, x_r} : Set ℝ) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    have hmem := mem_interiorDomain.mp h1
    rcases h2 with rfl | rfl <;> linarith [hmem.1, hmem.2]

/-- When $x_l \le x_r$, the exterior domain $\Omega_{\mathrm{out}}$ is disjoint from the interface
$\{x_l, x_r\}$. -/
lemma disjoint_exteriorDomain_boundary {x_l x_r : ℝ} (hxlr : x_l ≤ x_r) :
    Disjoint (exteriorDomain x_l x_r) ({x_l, x_r} : Set ℝ) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases h2 with h2 | h2 <;> subst h2 <;> rcases h1 with h | h
    · exact lt_irrefl _ (mem_leftExteriorDomain.mp h)
    · linarith [mem_rightExteriorDomain.mp h]
    · linarith [mem_leftExteriorDomain.mp h]
    · exact lt_irrefl _ (mem_rightExteriorDomain.mp h)

/-- Complement of `interiorDomain x_l x_r`. -/
lemma compl_interiorDomain (x_l x_r : ℝ) :
    (interiorDomain x_l x_r)ᶜ = Set.Iic x_l ∪ Set.Ici x_r := by
  ext x; simp only [Set.mem_compl_iff, mem_interiorDomain, Set.mem_union, Set.mem_Iic, Set.mem_Ici]
  exact not_and_or.trans (or_congr not_lt not_lt)

/-- Complement of `exteriorDomain x_l x_r`. -/
lemma compl_exteriorDomain (x_l x_r : ℝ) :
    (exteriorDomain x_l x_r)ᶜ = Set.Icc x_l x_r := by
  ext x; simp only [Set.mem_compl_iff, mem_exteriorDomain, Set.mem_Icc]
  exact not_or.trans (and_congr not_lt not_lt)

/-- For $x_l < x_r$, $\Omega_{\mathrm{in}} \cup \Omega_{\mathrm{out}} = \mathbb{R} \setminus
\{x_l, x_r\}$. -/
lemma interiorDomain_union_exteriorDomain {x_l x_r : ℝ} (hxlr : x_l < x_r) :
    interiorDomain x_l x_r ∪ exteriorDomain x_l x_r = ({x_l, x_r} : Set ℝ)ᶜ := by
  ext x; simp only [Set.mem_union, mem_interiorDomain, mem_exteriorDomain, Set.mem_compl_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨by rintro (⟨h1, h2⟩ | h1 | h2) <;> exact ⟨by linarith [hxlr], by linarith [hxlr]⟩,
    fun ⟨h1, h2⟩ ↦ by
      rcases lt_trichotomy x x_l with h | rfl | h
      · exact Or.inr (Or.inl h)
      · exact absurd rfl h1
      · rcases lt_trichotomy x x_r with h' | rfl | h'
        · exact Or.inl ⟨h, h'⟩
        · exact absurd rfl h2
        · exact Or.inr (Or.inr h')⟩

/-- Full spatial partition $\mathbb{R} = \Omega_{\mathrm{in}} \cup \{x_l, x_r\} \cup
\Omega_{\mathrm{out}}$. -/
lemma univ_eq_interiorDomain_union_boundary_union_exteriorDomain (x_l x_r : ℝ) :
    (Set.univ : Set ℝ) = interiorDomain x_l x_r ∪ {x_l, x_r} ∪ exteriorDomain x_l x_r := by
  ext x; simp only [Set.mem_univ, Set.mem_union, mem_interiorDomain, Set.mem_insert_iff,
    Set.mem_singleton_iff, mem_exteriorDomain, true_iff]
  rcases lt_trichotomy x x_l with h | rfl | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr (Or.inl rfl))
  · rcases lt_trichotomy x x_r with h' | rfl | h'
    · exact Or.inl (Or.inl ⟨h, h'⟩)
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr h')

/-- Topological frontier of $\Omega_{\mathrm{in}} = (x_l, x_r)$ for $x_l < x_r$. -/
lemma frontier_interiorDomain {x_l x_r : ℝ} (hxlr : x_l < x_r) :
    frontier (interiorDomain x_l x_r) = ({x_l, x_r} : Set ℝ) := frontier_Ioo hxlr

/-! ### 2. Coupled Interior-Exterior Schrödinger Transmission Problem -/

/-- Glued spacetime field coinciding with `v` on $\Omega_{\mathrm{in}} = (x_l, x_r)$ and with `w`
on $\mathbb{R} \setminus \Omega_{\mathrm{in}} = (-\infty, x_l] \cup [x_r, \infty)$. -/
noncomputable def gluedField (x_l x_r : ℝ) (v w : ℝ → ℝ → ℂ) (x t : ℝ) : ℂ :=
  @ite ℂ (x ∈ interiorDomain x_l x_r) (Classical.propDecidable _) (v x t) (w x t)

/-- Definitional unfolding of `gluedField`. -/
lemma gluedField_def (x_l x_r : ℝ) (v w : ℝ → ℝ → ℂ) (x t : ℝ) :
    gluedField x_l x_r v w x t =
      @ite ℂ (x ∈ interiorDomain x_l x_r) (Classical.propDecidable _) (v x t) (w x t) := by rfl

@[simp, grind =]
lemma gluedField_of_mem_interiorDomain {x_l x_r : ℝ} (v w : ℝ → ℝ → ℂ) {x : ℝ}
    (hx : x ∈ interiorDomain x_l x_r) (t : ℝ) :
    gluedField x_l x_r v w x t = v x t := by
  rw [gluedField_def, ite_eq_left hx]

@[simp, grind =]
lemma gluedField_of_notMem_interiorDomain {x_l x_r : ℝ} (v w : ℝ → ℝ → ℂ) {x : ℝ}
    (hx : x ∉ interiorDomain x_l x_r) (t : ℝ) :
    gluedField x_l x_r v w x t = w x t := by
  rw [gluedField_def, ite_eq_right hx]

@[simp]
lemma gluedField_self (x_l x_r : ℝ) (ψ : ℝ → ℝ → ℂ) :
    gluedField x_l x_r ψ ψ = ψ := by
  ext x t; by_cases hx : x ∈ interiorDomain x_l x_r <;> simp [hx]

/-- Full-line one-dimensional time-dependent Schrödinger problem on $\mathbb{R} \times [0, \infty)$:
$\mathrm{i}\,\partial_t \psi + \partial_x^2 \psi = V \psi$ on $\mathbb{R} \times (0, \infty)$,
far-field decay $\lim_{|x| \to \infty} \psi(x, t) = 0$ for $t \ge 0$, and initial condition
$\psi(x, 0) = \psi_{\mathrm{ini}}(x)$. -/
def IsFullLineSchrodinger (V : ℝ → ℝ → ℝ) (ψ_ini : ℝ → ℂ) (ψ : ℝ → ℝ → ℂ) : Prop :=
  (∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
    Complex.I * deriv (ψ x) t + deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x =
      (V x t : ℂ) * ψ x t) ∧
  (∀ t ∈ Set.Ici (0 : ℝ), Filter.Tendsto (fun x ↦ ψ x t) (Filter.cocompact ℝ) (nhds 0)) ∧
  (∀ x : ℝ, ψ x 0 = ψ_ini x)

/-- Unfolding characterization of `IsFullLineSchrodinger`. -/
@[simp, grind =]
theorem isFullLineSchrodinger_iff {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ} :
    IsFullLineSchrodinger V ψ_ini ψ ↔
      (∀ x : ℝ, ∀ t ∈ Set.Ioi (0 : ℝ),
        Complex.I * deriv (ψ x) t + deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x =
          (V x t : ℂ) * ψ x t) ∧
      (∀ t ∈ Set.Ici (0 : ℝ), Filter.Tendsto (fun x ↦ ψ x t) (Filter.cocompact ℝ) (nhds 0)) ∧
      (∀ x : ℝ, ψ x 0 = ψ_ini x) := Iff.rfl

/-- Bridge from `IsFullLineSchrodingerSol` to `IsFullLineSchrodinger`. -/
theorem IsFullLineSchrodingerSol.isFullLineSchrodinger
    {ψ : ℝ → ℝ → ℂ} {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ}
    (h : IsFullLineSchrodingerSol ψ V ψ_ini) :
    IsFullLineSchrodinger V ψ_ini ψ := by
  rw [isFullLineSchrodingerSol_def] at h
  obtain ⟨hpde, hfar, hic⟩ := h
  refine ⟨fun x t ht ↦ ?_, fun t ht ↦ hfar t (Set.mem_Ici.mp ht), hic⟩
  have heq := (hpde x t (Set.mem_Ioi.mp ht)).2.2.2
  change Complex.I * deriv (ψ x) t =
    -deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x + (V x t : ℂ) * ψ x t at heq
  linear_combination heq

/-- Coupled interior-exterior Schrödinger transmission problem on
$\Omega_{\mathrm{in}} = (x_l, x_r)$ and $\Omega_{\mathrm{out}} = (-\infty, x_l) \cup (x_r, \infty)$.
-/
def IsCoupledSchrodingerPair (x_l x_r : ℝ) (V : ℝ → ℝ → ℝ) (ψ_ini : ℝ → ℂ)
    (v w : ℝ → ℝ → ℂ) : Prop :=
  (∀ x ∈ interiorDomain x_l x_r, ∀ t ∈ Set.Ioi (0 : ℝ),
    Complex.I * deriv (v x) t + deriv (fun y ↦ deriv (fun z ↦ v z t) y) x =
      (V x t : ℂ) * v x t) ∧
  (∀ x ∈ exteriorDomain x_l x_r, ∀ t ∈ Set.Ioi (0 : ℝ),
    Complex.I * deriv (w x) t + deriv (fun y ↦ deriv (fun z ↦ w z t) y) x =
      (V x t : ℂ) * w x t) ∧
  (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
    v xb t = w xb t ∧ deriv (fun y ↦ v y t) xb = deriv (fun y ↦ w y t) xb) ∧
  ((∀ x ∈ interiorDomain x_l x_r, v x 0 = ψ_ini x) ∧
    (∀ x ∈ exteriorDomain x_l x_r, w x 0 = 0)) ∧
  (∀ t ∈ Set.Ioi (0 : ℝ), Filter.Tendsto (fun x ↦ w x t) (Filter.cocompact ℝ) (nhds 0))

/-- Unfolding characterization of `IsCoupledSchrodingerPair`. -/
@[simp, grind =]
theorem isCoupledSchrodingerPair_iff {x_l x_r : ℝ} {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ}
    {v w : ℝ → ℝ → ℂ} :
    IsCoupledSchrodingerPair x_l x_r V ψ_ini v w ↔
      (∀ x ∈ interiorDomain x_l x_r, ∀ t ∈ Set.Ioi (0 : ℝ),
        Complex.I * deriv (v x) t + deriv (fun y ↦ deriv (fun z ↦ v z t) y) x =
          (V x t : ℂ) * v x t) ∧
      (∀ x ∈ exteriorDomain x_l x_r, ∀ t ∈ Set.Ioi (0 : ℝ),
        Complex.I * deriv (w x) t + deriv (fun y ↦ deriv (fun z ↦ w z t) y) x =
          (V x t : ℂ) * w x t) ∧
      (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
        v xb t = w xb t ∧ deriv (fun y ↦ v y t) xb = deriv (fun y ↦ w y t) xb) ∧
      ((∀ x ∈ interiorDomain x_l x_r, v x 0 = ψ_ini x) ∧
        (∀ x ∈ exteriorDomain x_l x_r, w x 0 = 0)) ∧
      (∀ t ∈ Set.Ioi (0 : ℝ), Filter.Tendsto (fun x ↦ w x t) (Filter.cocompact ℝ) (nhds 0)) :=
  Iff.rfl

private lemma second_deriv_eqOn_open {U : Set ℝ} (hU : IsOpen U) {f g : ℝ → ℂ}
    (hfg : Set.EqOn f g U) {x : ℝ} (hx : x ∈ U) :
    deriv (fun y ↦ deriv f y) x = deriv (fun y ↦ deriv g y) x :=
  Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hx) fun _ hy ↦
    Filter.EventuallyEq.deriv_eq (eventually_of_mem (hU.mem_nhds hy) hfg))

private lemma match_of_eqOn_nhdsWithin {f g : ℝ → ℂ} {S : Set ℝ} {x₀ : ℝ}
    (hf : DifferentiableAt ℝ f x₀) (hg : DifferentiableAt ℝ g x₀)
    (hS_nhds : S ∈ 𝓝[S] x₀) [(𝓝[S] x₀).NeBot] (hS_ud : UniqueDiffWithinAt ℝ S x₀)
    (heq : ∀ y ∈ S, f y = g y) :
    f x₀ = g x₀ ∧ deriv f x₀ = deriv g x₀ := by
  have hval : f x₀ = g x₀ := tendsto_nhds_unique
    ((hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (eventually_of_mem hS_nhds heq))
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨hval, ((hf.hasDerivAt.hasDerivWithinAt.congr
    (fun y hy ↦ (heq y hy).symm) hval.symm).derivWithin hS_ud).symm.trans
    (hg.hasDerivAt.hasDerivWithinAt.derivWithin hS_ud)⟩

private lemma pde_at_boundary_of_limit {V : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ → ℂ} {S T : Set ℝ} {x₀ t : ℝ}
    [(𝓝[S] x₀).NeBot] (hS_sub : S ⊆ T)
    (hpde_S : ∀ y ∈ S, Complex.I * deriv (ψ y) t +
      deriv (fun z ↦ deriv (fun u ↦ ψ u t) z) y = (V y t : ℂ) * ψ y t)
    (hψ_cont : ContinuousAt (fun y ↦ ψ y t) x₀)
    (hψt_cont : ContinuousAt (fun y ↦ deriv (ψ y) t) x₀)
    (hψxx_cont : ContinuousAt (fun y ↦ deriv (fun z ↦ deriv (fun u ↦ ψ u t) z) y) x₀)
    (hV_cont : ContinuousWithinAt (fun y ↦ V y t) T x₀) :
    Complex.I * deriv (ψ x₀) t + deriv (fun z ↦ deriv (fun u ↦ ψ u t) z) x₀ =
      (V x₀ t : ℂ) * ψ x₀ t :=
  tendsto_nhds_unique
    ((((hψt_cont.const_mul Complex.I).add hψxx_cont).tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_of_mem self_mem_nhdsWithin hpde_S))
    (((Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt hV_cont).mono_left
      (nhdsWithin_mono x₀ hS_sub)).mul (hψ_cont.tendsto.mono_left nhdsWithin_le_nhds))

/-- Equivalence between the full-line Schrödinger problem (`IsFullLineSchrodinger`) for the glued
field `ψ = gluedField x_l x_r v w` and the coupled interior-exterior Schrödinger transmission
system (`IsCoupledSchrodingerPair`) when $\psi_{\mathrm{ini}}$ vanishes outside
$\Omega_{\mathrm{in}} = (x_l, x_r)$ and $\psi$ is $C^2$ in $x$. -/
theorem fullLineSchrodinger_iff_coupledSchrodinger {x_l x_r : ℝ} (hxlr : x_l < x_r)
    {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ} {v w : ℝ → ℝ → ℂ}
    (hψ_ini : ∀ x ∉ interiorDomain x_l x_r, ψ_ini x = 0)
    (hψ_c2 : ∀ t ∈ Set.Ioi (0 : ℝ), ContDiff ℝ 2 (fun x ↦ gluedField x_l x_r v w x t))
    (hψ_ic : Continuous (fun x ↦ gluedField x_l x_r v w x 0))
    (hψt_cont : ∀ t ∈ Set.Ioi (0 : ℝ), Continuous (fun x ↦ deriv (gluedField x_l x_r v w x) t))
    (hV_cont : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousWithinAt (fun x ↦ V x t) (Set.Iic x_l) x_l ∧
      ContinuousWithinAt (fun x ↦ V x t) (Set.Ici x_r) x_r)
    (hvw_diff : ∀ t ∈ Set.Ioi (0 : ℝ), ∀ xb ∈ ({x_l, x_r} : Set ℝ),
      DifferentiableAt ℝ (fun y ↦ v y t) xb ∧ DifferentiableAt ℝ (fun y ↦ w y t) xb) :
    IsFullLineSchrodinger V ψ_ini (gluedField x_l x_r v w) ↔
      IsCoupledSchrodingerPair x_l x_r V ψ_ini v w := by
  let ψ := gluedField x_l x_r v w
  have hcocomp_iff : ∀ t : ℝ,
      Filter.Tendsto (fun x ↦ ψ x t) (Filter.cocompact ℝ) (nhds 0) ↔
        Filter.Tendsto (fun x ↦ w x t) (Filter.cocompact ℝ) (nhds 0) := fun t ↦
    Filter.tendsto_congr' (by
      filter_upwards [(isCompact_Icc : IsCompact (Set.Icc x_l x_r)).compl_mem_cocompact] with x hx
      exact gluedField_of_notMem_interiorDomain v w (fun h ↦ hx (Set.Ioo_subset_Icc_self h)) t)
  constructor
  · rintro ⟨hpde, hfar, hic⟩
    refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
    · intro x hx t ht
      have h1 : Complex.I * deriv (ψ x) t + deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x =
          (V x t : ℂ) * ψ x t := hpde x t ht
      rwa [show ψ x = v x from funext fun s ↦ gluedField_of_mem_interiorDomain v w hx s,
        second_deriv_eqOn_open (isOpen_interiorDomain x_l x_r)
          (fun _ hy ↦ gluedField_of_mem_interiorDomain v w hy t) hx] at h1
    · intro x hx t ht
      have h1 : Complex.I * deriv (ψ x) t + deriv (fun y ↦ deriv (fun z ↦ ψ z t) y) x =
          (V x t : ℂ) * ψ x t := hpde x t ht
      have hxnot : x ∉ interiorDomain x_l x_r :=
        Set.disjoint_right.mp (disjoint_interiorDomain_exteriorDomain x_l x_r) hx
      rwa [show ψ x = w x from funext fun s ↦ gluedField_of_notMem_interiorDomain v w hxnot s,
        second_deriv_eqOn_open (isOpen_exteriorDomain x_l x_r)
          (fun _ hy ↦ gluedField_of_notMem_interiorDomain v w
            (Set.disjoint_right.mp (disjoint_interiorDomain_exteriorDomain x_l x_r) hy) t) hx] at h1
    · intro xb hxb t ht
      obtain ⟨hv_d, hw_d⟩ := hvw_diff t ht xb hxb
      have hψ_d := (hψ_c2 t ht).differentiable (by decide) xb
      rcases hxb with rfl | rfl
      · have : (𝓝[Set.Ioo xb x_r] xb).NeBot := nhdsWithin_Ioo_eq_nhdsGT hxlr ▸ inferInstance
        have hud : UniqueDiffWithinAt ℝ (Set.Ioo xb x_r) xb :=
          (uniqueDiffWithinAt_Ioi xb).mono_nhds (nhdsWithin_Ioo_eq_nhdsGT hxlr).ge
        have hv := match_of_eqOn_nhdsWithin hv_d hψ_d self_mem_nhdsWithin hud
          (fun y hy ↦ (gluedField_of_mem_interiorDomain v w hy t).symm)
        have hw := match_of_eqOn_nhdsWithin hw_d hψ_d self_mem_nhdsWithin
          (uniqueDiffWithinAt_Iic xb) (fun y hy ↦ (gluedField_of_notMem_interiorDomain v w
            (by simp only [mem_interiorDomain, not_and]; intro h; linarith [Set.mem_Iic.mp hy])
            t).symm)
        exact ⟨hv.1.trans hw.1.symm, hv.2.trans hw.2.symm⟩
      · have : (𝓝[Set.Ioo x_l xb] xb).NeBot := nhdsWithin_Ioo_eq_nhdsLT hxlr ▸ inferInstance
        have hud : UniqueDiffWithinAt ℝ (Set.Ioo x_l xb) xb :=
          (uniqueDiffWithinAt_Iio xb).mono_nhds (nhdsWithin_Ioo_eq_nhdsLT hxlr).ge
        have hv := match_of_eqOn_nhdsWithin hv_d hψ_d self_mem_nhdsWithin hud
          (fun y hy ↦ (gluedField_of_mem_interiorDomain v w hy t).symm)
        have hw := match_of_eqOn_nhdsWithin hw_d hψ_d self_mem_nhdsWithin
          (uniqueDiffWithinAt_Ici xb) (fun y hy ↦ (gluedField_of_notMem_interiorDomain v w
            (by simp only [mem_interiorDomain, not_and]; intro _ h; linarith [Set.mem_Ici.mp hy])
            t).symm)
        exact ⟨hv.1.trans hw.1.symm, hv.2.trans hw.2.symm⟩
    · intro x hx; rw [← hic x, gluedField_of_mem_interiorDomain v w hx 0]
    · intro x hx
      have hxnot : x ∉ interiorDomain x_l x_r :=
        Set.disjoint_right.mp (disjoint_interiorDomain_exteriorDomain x_l x_r) hx
      rw [← hψ_ini x hxnot, ← hic x, gluedField_of_notMem_interiorDomain v w hxnot 0]
    · intro t ht; exact (hcocomp_iff t).mp (hfar t (Set.Ioi_subset_Ici_self ht))
  · rintro ⟨hpde_in, hpde_out, _, ⟨hic_in, hic_out⟩, hfar_w⟩
    have hic_ext : ∀ x ∈ exteriorDomain x_l x_r, ψ x 0 = 0 := fun x hx ↦ by
      dsimp [ψ]
      rw [gluedField_of_notMem_interiorDomain v w
        (Set.disjoint_right.mp (disjoint_interiorDomain_exteriorDomain x_l x_r) hx) 0, hic_out x hx]
    have hic_all : ∀ x : ℝ, ψ x 0 = ψ_ini x := fun x ↦ by
      rcases lt_trichotomy x x_l with hlt | hxl | hgt
      · rw [hic_ext x (Or.inl hlt), hψ_ini x (by simp [hlt.le])]
      · subst hxl
        have hlim : Filter.Tendsto (fun y ↦ ψ y 0) (𝓝[Set.Iio x] x) (nhds 0) :=
          tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
            fun y hy ↦ (hic_ext y (mem_exteriorDomain.mpr (Or.inl hy))).symm)
        have h0 : ψ x 0 = 0 := tendsto_nhds_unique
          (hψ_ic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
        rw [h0, hψ_ini x (by simp)]
      · rcases lt_trichotomy x x_r with hlt' | hxr | hgt'
        · dsimp [ψ]; rw [gluedField_of_mem_interiorDomain v w ⟨hgt, hlt'⟩ 0, hic_in x ⟨hgt, hlt'⟩]
        · subst hxr
          have hlim : Filter.Tendsto (fun y ↦ ψ y 0) (𝓝[Set.Ioi x] x) (nhds 0) :=
            tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin
              fun y hy ↦ (hic_ext y (mem_exteriorDomain.mpr (Or.inr hy))).symm)
          have h0 : ψ x 0 = 0 := tendsto_nhds_unique
            (hψ_ic.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
          rw [h0, hψ_ini x (by simp)]
        · rw [hic_ext x (Or.inr hgt'), hψ_ini x (by simp [hgt'.le])]
    refine ⟨?_, ?_, hic_all⟩
    · intro x t ht
      have hxx_cont : Continuous (fun y ↦ deriv (fun z ↦ deriv (fun u ↦ ψ u t) z) y) :=
        (hψ_c2 t ht).continuous_iteratedDeriv 2 (by decide) |>.congr fun y ↦ by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hpde_ext : ∀ y ∈ exteriorDomain x_l x_r,
          Complex.I * deriv (ψ y) t + deriv (fun z ↦ deriv (fun u ↦ ψ u t) z) y =
            (V y t : ℂ) * ψ y t := fun y hy ↦ by
        have h1 := hpde_out y hy t ht
        have hynot : y ∉ interiorDomain x_l x_r :=
          Set.disjoint_right.mp (disjoint_interiorDomain_exteriorDomain x_l x_r) hy
        have h_eq1 : ψ y = w y := funext fun s ↦ gluedField_of_notMem_interiorDomain v w hynot s
        have h_eq2 : deriv (fun z ↦ deriv (fun u ↦ ψ u t) z) y =
            deriv (fun z ↦ deriv (fun u ↦ w u t) z) y :=
          second_deriv_eqOn_open (isOpen_exteriorDomain x_l x_r)
            (fun _ hz ↦ gluedField_of_notMem_interiorDomain v w
              (Set.disjoint_right.mp (disjoint_interiorDomain_exteriorDomain x_l x_r) hz) t) hy
        rw [h_eq1, h_eq2]
        exact h1
      rcases lt_trichotomy x x_l with hlt | hxl | hgt
      · exact hpde_ext x (Or.inl hlt)
      · subst hxl
        exact pde_at_boundary_of_limit Set.Iio_subset_Iic_self
          (fun y hy ↦ hpde_ext y (Or.inl hy)) (hψ_c2 t ht).continuous.continuousAt
          (hψt_cont t ht).continuousAt hxx_cont.continuousAt (hV_cont t ht).1
      · rcases lt_trichotomy x x_r with hlt' | hxr | hgt'
        · have h1 := hpde_in x ⟨hgt, hlt'⟩ t ht
          have h_eq1 : gluedField x_l x_r v w x = v x :=
            funext fun s ↦ gluedField_of_mem_interiorDomain v w ⟨hgt, hlt'⟩ s
          have h_eq2 : deriv (fun z ↦ deriv (fun u ↦ gluedField x_l x_r v w u t) z) x =
              deriv (fun z ↦ deriv (fun u ↦ v u t) z) x :=
            second_deriv_eqOn_open (isOpen_interiorDomain x_l x_r)
              (fun _ hz ↦ gluedField_of_mem_interiorDomain v w hz t) ⟨hgt, hlt'⟩
          rw [h_eq1, h_eq2]
          exact h1
        · subst hxr
          exact pde_at_boundary_of_limit Set.Ioi_subset_Ici_self
            (fun y hy ↦ hpde_ext y (Or.inr hy)) (hψ_c2 t ht).continuous.continuousAt
            (hψt_cont t ht).continuousAt hxx_cont.continuousAt (hV_cont t ht).2
        · exact hpde_ext x (Or.inr hgt')
    · intro t ht
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | ht_pos
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [(isCompact_Icc : IsCompact (Set.Icc x_l x_r)).compl_mem_cocompact] with x hx
        change 0 = ψ x 0
        rw [hic_all x]; exact (hψ_ini x fun h ↦ hx (Set.Ioo_subset_Icc_self h)).symm
      · exact (hcocomp_iff t).mpr (hfar_w t ht_pos)

/-- Specialization of `fullLineSchrodinger_iff_coupledSchrodinger` to a single full-line field
`ψ` split into interior and exterior restrictions `v = ψ` and `w = ψ`. -/
theorem fullLineSchrodinger_iff_coupledSchrodinger_self {x_l x_r : ℝ} (hxlr : x_l < x_r)
    {V : ℝ → ℝ → ℝ} {ψ_ini : ℝ → ℂ} {ψ : ℝ → ℝ → ℂ}
    (hψ_ini : ∀ x ∉ interiorDomain x_l x_r, ψ_ini x = 0)
    (hψ_c2 : ∀ t ∈ Set.Ioi (0 : ℝ), ContDiff ℝ 2 (fun x ↦ ψ x t))
    (hψ_ic : Continuous (fun x ↦ ψ x 0))
    (hψt_cont : ∀ t ∈ Set.Ioi (0 : ℝ), Continuous (fun x ↦ deriv (ψ x) t))
    (hV_cont : ∀ t ∈ Set.Ioi (0 : ℝ),
      ContinuousWithinAt (fun x ↦ V x t) (Set.Iic x_l) x_l ∧
      ContinuousWithinAt (fun x ↦ V x t) (Set.Ici x_r) x_r) :
    IsFullLineSchrodinger V ψ_ini ψ ↔ IsCoupledSchrodingerPair x_l x_r V ψ_ini ψ ψ := by
  have h := fullLineSchrodinger_iff_coupledSchrodinger hxlr hψ_ini
    (by simpa [gluedField_self] using hψ_c2) (by simpa [gluedField_self] using hψ_ic)
    (by simpa [gluedField_self] using hψt_cont) hV_cont
    (fun t ht xb _ ↦ ⟨(hψ_c2 t ht).differentiable (by decide) xb,
      (hψ_c2 t ht).differentiable (by decide) xb⟩)
  simpa [gluedField_self] using h

/-! ### 3. Exterior Laplace ODE & Source Sign Discrepancy -/

/-- Spacetime regularity and uniform exponential growth bounds with abscissa $\sigma_0$ for a
field $u : \mathbb{R} \to \mathbb{R} \to \mathbb{C}$ on an open spatial domain
$U \subseteq \mathbb{R}$. -/
def HasHalfPlaneSchrodingerBounds (U : Set ℝ) (u : ℝ → ℝ → ℂ) (M σ₀ : ℝ) : Prop :=
  (∀ x ∈ U, ContinuousOn (u x) (Set.Ici 0)) ∧
  (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (u x) t) ∧
  (∀ x ∈ U, MeasureTheory.AEStronglyMeasurable (fun t ↦ deriv (u x) t)
    (MeasureTheory.volume.restrict (Set.Ioi 0))) ∧
  (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
  (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
    DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x) ∧
  (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖u x t‖ ≤ M * Real.exp (σ₀ * t)) ∧
  (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv (u x) t‖ ≤ M * Real.exp (σ₀ * t)) ∧
  (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
    ‖deriv (fun y ↦ u y t) x‖ ≤ M * Real.exp (σ₀ * t)) ∧
  (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
    ‖deriv (fun y ↦ deriv (fun z ↦ u z t) y) x‖ ≤ M * Real.exp (σ₀ * t))

/-- Unfolding characterization of `HasHalfPlaneSchrodingerBounds`. -/
@[simp, grind =]
theorem hasHalfPlaneSchrodingerBounds_iff {U : Set ℝ} {u : ℝ → ℝ → ℂ} {M σ₀ : ℝ} :
    HasHalfPlaneSchrodingerBounds U u M σ₀ ↔
      (∀ x ∈ U, ContinuousOn (u x) (Set.Ici 0)) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (u x) t) ∧
      (∀ x ∈ U, MeasureTheory.AEStronglyMeasurable (fun t ↦ deriv (u x) t)
        (MeasureTheory.volume.restrict (Set.Ioi 0))) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (fun y ↦ u y t) x) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
        DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u z t) y) x) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖u x t‖ ≤ M * Real.exp (σ₀ * t)) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ), ‖deriv (u x) t‖ ≤ M * Real.exp (σ₀ * t)) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖deriv (fun y ↦ u y t) x‖ ≤ M * Real.exp (σ₀ * t)) ∧
      (∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖deriv (fun y ↦ deriv (fun z ↦ u z t) y) x‖ ≤ M * Real.exp (σ₀ * t)) := Iff.rfl

private lemma hasHalfPlaneSchrodingerBounds_mono_const {U : Set ℝ} {u : ℝ → ℝ → ℂ}
    {M₁ M₂ σ₀ : ℝ} (hM : M₁ ≤ M₂) (h : HasHalfPlaneSchrodingerBounds U u M₁ σ₀) :
    HasHalfPlaneSchrodingerBounds U u M₂ σ₀ := by
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4⟩ := h
  exact ⟨a1, a2, a3, a4, a5,
    fun x hx t ht ↦ (b1 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le),
    fun x hx t ht ↦ (b2 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le),
    fun x hx t ht ↦ (b3 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le),
    fun x hx t ht ↦ (b4 x hx t ht).trans (mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le)⟩

private lemma hasHalfPlaneSchrodingerBounds_of_eqOn {U V : Set ℝ} (hV : IsOpen V) (hVU : V ⊆ U)
    {u₁ u₂ : ℝ → ℝ → ℂ} {M σ₀ : ℝ} (heq : ∀ t : ℝ, Set.EqOn (fun y ↦ u₁ y t) (fun y ↦ u₂ y t) V)
    (h : HasHalfPlaneSchrodingerBounds U u₁ M σ₀) :
    HasHalfPlaneSchrodingerBounds V u₂ M σ₀ := by
  obtain ⟨a1, a2, a3, a4, a5, b1, b2, b3, b4⟩ := h
  have hu_eq : ∀ x ∈ V, u₂ x = u₁ x := fun x hx ↦ funext fun t ↦ (heq t hx).symm
  refine ⟨fun x hx ↦ hu_eq x hx ▸ a1 x (hVU hx),
    fun x hx t ht ↦ hu_eq x hx ▸ a2 x (hVU hx) t ht,
    fun x hx ↦ hu_eq x hx ▸ a3 x (hVU hx),
    fun x hx t ht ↦ (a4 x (hVU hx) t ht).congr_of_eventuallyEq
      (eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ (heq t hy).symm),
    fun x hx t ht ↦ (a5 x (hVU hx) t ht).congr_of_eventuallyEq
      (eventually_of_mem (hV.mem_nhds hx) fun y hy ↦
        Filter.EventuallyEq.deriv_eq
          (eventually_of_mem (hV.mem_nhds hy) fun z hz ↦ (heq t hz).symm)),
    fun x hx t ht ↦ by
      have hx_eq : u₁ x t = u₂ x t := heq t hx
      rw [← hx_eq]; exact b1 x (hVU hx) t ht,
    fun x hx t ht ↦ by rw [hu_eq x hx]; exact b2 x (hVU hx) t ht,
    fun x hx t ht ↦ by
      rw [← Filter.EventuallyEq.deriv_eq (eventually_of_mem (hV.mem_nhds hx) (heq t))]
      exact b3 x (hVU hx) t ht,
    fun x hx t ht ↦ by
      rw [← second_deriv_eqOn_open hV (heq t) hx]; exact b4 x (hVU hx) t ht⟩

private lemma exterior_laplace_ode_aux {U : Set ℝ} (hU : IsOpen U)
    {w : ℝ → ℝ → ℂ} {V₀ M σ₀ : ℝ}
    (hic : ∀ x ∈ U, w x 0 = 0)
    (hpde : ∀ x ∈ U, ∀ t ∈ Set.Ioi (0 : ℝ),
      Complex.I * deriv (w x) t + deriv (fun y ↦ deriv (fun z ↦ w z t) y) x =
        (V₀ : ℂ) * w x t)
    (hreg : HasHalfPlaneSchrodingerBounds U w M σ₀)
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ U) :
    deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s)) x =
      (-Complex.I * s + (V₀ : ℂ)) * PaleyWiener.oneSidedLaplace (w x) s := by
  obtain ⟨ht_cont, ht_diff, hut_meas, hx_diff, hxx_diff, hb, hbt, hbx, hbxx⟩ := hreg
  exact PDE.exterior_laplace_ode_of_schrodinger U hU w (fun y t ↦ deriv (w y) t)
    (fun y t ↦ deriv (fun z ↦ deriv (fun u ↦ w u t) z) y) V₀ M σ₀ hic ht_cont
    (fun y hy t ht ↦ (ht_diff y hy t ht).hasDerivAt) hut_meas hx_diff
    (fun y hy t ht ↦ (hxx_diff y hy t ht).hasDerivAt) hb hbt hbx hbxx hpde hs hx

/-- Right exterior Laplace ODE on $\Omega_r = (x_r, \infty)$. -/
theorem rightExterior_laplace_ode_of_coupled {x_l x_r : ℝ} {V : ℝ → ℝ → ℝ}
    {ψ_ini : ℝ → ℂ} {v w : ℝ → ℝ → ℂ} {V_r M σ₀ : ℝ}
    (hpair : IsCoupledSchrodingerPair x_l x_r V ψ_ini v w)
    (hV_r : ∀ x ∈ rightExteriorDomain x_r, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_r)
    (hreg : HasHalfPlaneSchrodingerBounds (rightExteriorDomain x_r) w M σ₀)
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ rightExteriorDomain x_r) :
    deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s)) x =
      (-Complex.I * s + (V_r : ℂ)) * PaleyWiener.oneSidedLaplace (w x) s :=
  exterior_laplace_ode_aux (isOpen_rightExteriorDomain x_r)
    (fun y hy ↦ hpair.2.2.2.1.2 y (Or.inr hy))
    (fun y hy t ht ↦ by have h := hpair.2.1 y (Or.inr hy) t ht; rwa [hV_r y hy t ht] at h)
    hreg hs hx

/-- Left exterior Laplace ODE on $\Omega_l = (-\infty, x_l)$. -/
theorem leftExterior_laplace_ode_of_coupled {x_l x_r : ℝ} {V : ℝ → ℝ → ℝ}
    {ψ_ini : ℝ → ℂ} {v w : ℝ → ℝ → ℂ} {V_l M σ₀ : ℝ}
    (hpair : IsCoupledSchrodingerPair x_l x_r V ψ_ini v w)
    (hV_l : ∀ x ∈ leftExteriorDomain x_l, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_l)
    (hreg : HasHalfPlaneSchrodingerBounds (leftExteriorDomain x_l) w M σ₀)
    {s : ℂ} (hs : σ₀ < s.re) {x : ℝ} (hx : x ∈ leftExteriorDomain x_l) :
    deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s)) x =
      (-Complex.I * s + (V_l : ℂ)) * PaleyWiener.oneSidedLaplace (w x) s :=
  exterior_laplace_ode_aux (isOpen_leftExteriorDomain x_l)
    (fun y hy ↦ hpair.2.2.2.1.2 y (Or.inl hy))
    (fun y hy t ht ↦ by have h := hpair.2.1 y (Or.inl hy) t ht; rwa [hV_l y hy t ht] at h)
    hreg hs hx

/-- Repaired right exterior Laplace solution
$\widehat{w}(x, s) = \exp(-\sqrt{-\mathrm{i} s + V_r}\,(x - x_r))\,\widehat{v}(x_r, s)$. -/
noncomputable def repairedRightExteriorLaplace (vHat_xr : ℂ) (V_r : ℝ) (s : ℂ)
    (x_r x : ℝ) : ℂ :=
  Complex.exp (-PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat_xr

/-- Definitional unfolding of `repairedRightExteriorLaplace`. -/
lemma repairedRightExteriorLaplace_def (vHat_xr : ℂ) (V_r : ℝ) (s : ℂ) :
    repairedRightExteriorLaplace vHat_xr V_r s = fun x_r x ↦
      Complex.exp (-PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat_xr := by rfl

@[simp, grind =]
lemma repairedRightExteriorLaplace_apply (vHat_xr : ℂ) (V_r : ℝ) (s : ℂ) (x_r x : ℝ) :
    repairedRightExteriorLaplace vHat_xr V_r s x_r x =
      Complex.exp (-PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat_xr := by rfl

/-- Source paper's right exterior Laplace formula with positive exponent sign
$\exp(+\sqrt{-\mathrm{i} s + V_r}\,(x - x_r))\,\widehat{v}(x_r, s)$. -/
noncomputable def paperWrongRightExteriorLaplace (vHat_xr : ℂ) (V_r : ℝ) (s : ℂ)
    (x_r x : ℝ) : ℂ :=
  Complex.exp (PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat_xr

/-- Definitional unfolding of `paperWrongRightExteriorLaplace`. -/
lemma paperWrongRightExteriorLaplace_def (vHat_xr : ℂ) (V_r : ℝ) (s : ℂ) :
    paperWrongRightExteriorLaplace vHat_xr V_r s = fun x_r x ↦
      Complex.exp (PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat_xr := by rfl

@[simp, grind =]
lemma paperWrongRightExteriorLaplace_apply (vHat_xr : ℂ) (V_r : ℝ) (s : ℂ) (x_r x : ℝ) :
    paperWrongRightExteriorLaplace vHat_xr V_r s x_r x =
      Complex.exp (PDE.schrodingerDispersionRoot s V_r * ((x - x_r : ℝ) : ℂ)) * vHat_xr := by rfl

/-- Outgoing left exterior Laplace solution
$\widehat{w}(x, s) = \exp(+\sqrt{-\mathrm{i} s + V_l}\,(x - x_l))\,\widehat{v}(x_l, s)$ on
$(-\infty, x_l]$. -/
noncomputable def repairedLeftExteriorLaplace (vHat_xl : ℂ) (V_l : ℝ) (s : ℂ)
    (x_l x : ℝ) : ℂ :=
  Complex.exp (PDE.schrodingerDispersionRoot s V_l * ((x - x_l : ℝ) : ℂ)) * vHat_xl

/-- Definitional unfolding of `repairedLeftExteriorLaplace`. -/
lemma repairedLeftExteriorLaplace_def (vHat_xl : ℂ) (V_l : ℝ) (s : ℂ) :
    repairedLeftExteriorLaplace vHat_xl V_l s = fun x_l x ↦
      Complex.exp (PDE.schrodingerDispersionRoot s V_l * ((x - x_l : ℝ) : ℂ)) * vHat_xl := by rfl

@[simp, grind =]
lemma repairedLeftExteriorLaplace_apply (vHat_xl : ℂ) (V_l : ℝ) (s : ℂ) (x_l x : ℝ) :
    repairedLeftExteriorLaplace vHat_xl V_l s x_l x =
      Complex.exp (PDE.schrodingerDispersionRoot s V_l * ((x - x_l : ℝ) : ℂ)) * vHat_xl := by rfl

private lemma hasDerivAt_cexp_const_mul_sub_const (r : ℂ) (x_r : ℝ) (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (r * ((y - x_r : ℝ) : ℂ)) * c)
      (r * Complex.exp (r * ((x - x_r : ℝ) : ℂ)) * c) x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ ((y - x_r : ℝ) : ℂ)) 1 x := by
    simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt.sub_const (x_r : ℂ)
  simpa only [mul_one, mul_comm (Complex.exp _)] using (hsub.const_mul r).cexp.mul_const c

/-- Counterexample refuting the positive exponent sign in the source paper's right exterior
Laplace formula: for every $s \in \mathbb{C}$ with $\mathrm{Re}(s) > 0$, $V_r, x_r \in \mathbb{R}$,
and nonzero boundary datum $\widehat{v}_{x_r} \ne 0$,
`paperWrongRightExteriorLaplace vHat_xr V_r s x_r` fails to belong to $L^2((x_r, \infty))$ AND
its derivative at $x_r$ differs from $-\sqrt{-\mathrm{i} s + V_r}\,\widehat{v}_{x_r}$. -/
theorem paperBoundaryLaplace_counterexample {s : ℂ} (hs : 0 < s.re) (V_r x_r : ℝ)
    {vHat_xr : ℂ} (hv : vHat_xr ≠ 0) :
    ¬ MeasureTheory.MemLp (paperWrongRightExteriorLaplace vHat_xr V_r s x_r) 2
        (MeasureTheory.volume.restrict (Set.Ioi x_r)) ∧
      deriv (paperWrongRightExteriorLaplace vHat_xr V_r s x_r) x_r ≠
        -PDE.schrodingerDispersionRoot s V_r * vHat_xr := by
  set lam : ℂ := PDE.schrodingerDispersionRoot s V_r
  have hlam_re : 0 < lam.re := PDE.re_schrodingerDispersionRoot_pos hs V_r
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hlam_re; exact lt_irrefl 0 hlam_re
  let c : ℂ := Complex.exp (-lam * (x_r : ℂ)) * vHat_xr
  refine ⟨?_, ?_⟩
  · rw [show paperWrongRightExteriorLaplace vHat_xr V_r s x_r =
        fun x : ℝ ↦ c * Complex.exp (lam * (x : ℂ)) + (0 : ℂ) * Complex.exp (-lam * (x : ℂ)) from
      funext fun x ↦ by
        simp only [paperWrongRightExteriorLaplace_apply, zero_mul, add_zero, c]
        calc Complex.exp (lam * ((x - x_r : ℝ) : ℂ)) * vHat_xr
          _ = Complex.exp (-lam * (x_r : ℂ) + lam * (x : ℂ)) * vHat_xr := by
            congr 2; push_cast; ring
          _ = (Complex.exp (-lam * (x_r : ℂ)) * Complex.exp (lam * (x : ℂ))) * vHat_xr := by
            rw [Complex.exp_add]
          _ = (Complex.exp (-lam * (x_r : ℂ)) * vHat_xr) * Complex.exp (lam * (x : ℂ)) := by ring]
    exact (PDE.memLp_Ioi_cexp_add_iff hlam_re x_r).not.mpr
      (mul_ne_zero (Complex.exp_ne_zero _) hv)
  · have hd_val :
        deriv (paperWrongRightExteriorLaplace vHat_xr V_r s x_r) x_r = lam * vHat_xr := by
      have h := (hasDerivAt_cexp_const_mul_sub_const lam x_r vHat_xr x_r).deriv
      simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
      exact h
    rw [hd_val]
    intro heq
    have h2 : (2 : ℂ) * (lam * vHat_xr) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp h2 with h | h
    · exact (by norm_num : (2 : ℂ) ≠ 0) h
    · exact (mul_ne_zero hlam_ne hv) h

/-- Verification of the repaired right exterior Laplace formula: for $\mathrm{Re}(s) > 0$,
`repairedRightExteriorLaplace vHat_xr V_r s x_r` belongs to $L^2((x_r, \infty))$ AND has spatial
derivative $-\sqrt{-\mathrm{i} s + V_r}\,\widehat{v}_{x_r}$ at $x_r$. -/
theorem repairedRightExteriorLaplace_memLp_and_deriv {s : ℂ} (hs : 0 < s.re)
    (V_r x_r : ℝ) (vHat_xr : ℂ) :
    MeasureTheory.MemLp (repairedRightExteriorLaplace vHat_xr V_r s x_r) 2
        (MeasureTheory.volume.restrict (Set.Ioi x_r)) ∧
      deriv (repairedRightExteriorLaplace vHat_xr V_r s x_r) x_r =
        -PDE.schrodingerDispersionRoot s V_r * vHat_xr := by
  set lam : ℂ := PDE.schrodingerDispersionRoot s V_r
  have hlam_re : 0 < lam.re := PDE.re_schrodingerDispersionRoot_pos hs V_r
  let c : ℂ := Complex.exp (lam * (x_r : ℂ)) * vHat_xr
  refine ⟨?_, ?_⟩
  · rw [show repairedRightExteriorLaplace vHat_xr V_r s x_r =
        fun x : ℝ ↦ (0 : ℂ) * Complex.exp (lam * (x : ℂ)) + c * Complex.exp (-lam * (x : ℂ)) from
      funext fun x ↦ by
        simp only [repairedRightExteriorLaplace_apply, zero_mul, zero_add, c]
        calc Complex.exp (-lam * ((x - x_r : ℝ) : ℂ)) * vHat_xr
          _ = Complex.exp (lam * (x_r : ℂ) + -lam * (x : ℂ)) * vHat_xr := by
            congr 2; push_cast; ring
          _ = (Complex.exp (lam * (x_r : ℂ)) * Complex.exp (-lam * (x : ℂ))) * vHat_xr := by
            rw [Complex.exp_add]
          _ = (Complex.exp (lam * (x_r : ℂ)) * vHat_xr) * Complex.exp (-lam * (x : ℂ)) := by ring]
    exact (PDE.memLp_Ioi_cexp_add_iff hlam_re x_r).mpr rfl
  · have h := (hasDerivAt_cexp_const_mul_sub_const (-lam) x_r vHat_xr x_r).deriv
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    exact h

/-- Verification of the left exterior Laplace formula: for $\mathrm{Re}(s) > 0$,
`repairedLeftExteriorLaplace vHat_xl V_l s x_l` belongs to $L^2((-\infty, x_l))$ AND satisfies
$-\partial_x \widehat{w}(x_l, s) = -\sqrt{-\mathrm{i} s + V_l}\,\widehat{v}_{x_l}$ (i.e.
$\partial_x \widehat{w}(x_l, s) = \sqrt{-\mathrm{i} s + V_l}\,\widehat{v}_{x_l}$). -/
theorem repairedLeftExteriorLaplace_memLp_and_deriv {s : ℂ} (hs : 0 < s.re)
    (V_l x_l : ℝ) (vHat_xl : ℂ) :
    MeasureTheory.MemLp (repairedLeftExteriorLaplace vHat_xl V_l s x_l) 2
        (MeasureTheory.volume.restrict (Set.Iio x_l)) ∧
      deriv (repairedLeftExteriorLaplace vHat_xl V_l s x_l) x_l =
        PDE.schrodingerDispersionRoot s V_l * vHat_xl := by
  set lam : ℂ := PDE.schrodingerDispersionRoot s V_l
  have hlam_re : 0 < lam.re := PDE.re_schrodingerDispersionRoot_pos hs V_l
  let c : ℂ := Complex.exp (-lam * (x_l : ℂ)) * vHat_xl
  refine ⟨?_, ?_⟩
  · rw [show repairedLeftExteriorLaplace vHat_xl V_l s x_l =
        fun x : ℝ ↦ c * Complex.exp (lam * (x : ℂ)) + (0 : ℂ) * Complex.exp (-lam * (x : ℂ)) from
      funext fun x ↦ by
        simp only [repairedLeftExteriorLaplace_apply, zero_mul, add_zero, c]
        calc Complex.exp (lam * ((x - x_l : ℝ) : ℂ)) * vHat_xl
          _ = Complex.exp (-lam * (x_l : ℂ) + lam * (x : ℂ)) * vHat_xl := by
            congr 2; push_cast; ring
          _ = (Complex.exp (-lam * (x_l : ℂ)) * Complex.exp (lam * (x : ℂ))) * vHat_xl := by
            rw [Complex.exp_add]
          _ = (Complex.exp (-lam * (x_l : ℂ)) * vHat_xl) * Complex.exp (lam * (x : ℂ)) := by ring]
    exact (PDE.memLp_Iio_cexp_add_iff hlam_re x_l).mpr rfl
  · have h := (hasDerivAt_cexp_const_mul_sub_const lam x_l vHat_xl x_l).deriv
    simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
    exact h

/-- Right exterior half-line radiation representation and Robin boundary law for a coupled
Schrödinger pair whose Laplace-transformed exterior field lies in $L^2((x_r, \infty))$. -/
theorem rightExterior_radiation_of_coupled {x_l x_r : ℝ} {V : ℝ → ℝ → ℝ}
    {ψ_ini : ℝ → ℂ} {v w : ℝ → ℝ → ℂ} {V_r M σ₀ : ℝ}
    (hpair : IsCoupledSchrodingerPair x_l x_r V ψ_ini v w)
    (hV_r : ∀ x ∈ rightExteriorDomain x_r, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_r)
    (hreg : HasHalfPlaneSchrodingerBounds (rightExteriorDomain x_r) w M σ₀)
    {s : ℂ} (hs_pos : 0 < s.re) (hs_absc : σ₀ < s.re)
    (hw_cont : ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Ici x_r))
    (hw_c2 : ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Ioi x_r))
    (hw_l2 : MeasureTheory.MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) 2
      (MeasureTheory.volume.restrict (Set.Ioi x_r))) :
    (∀ x ∈ Set.Ici x_r, PaleyWiener.oneSidedLaplace (w x) s =
      repairedRightExteriorLaplace (PaleyWiener.oneSidedLaplace (v x_r) s) V_r s x_r x) ∧
    derivWithin (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Ici x_r) x_r =
      -PDE.schrodingerDispersionRoot s V_r * PaleyWiener.oneSidedLaplace (v x_r) s := by
  have htrace : PaleyWiener.oneSidedLaplace (w x_r) s = PaleyWiener.oneSidedLaplace (v x_r) s := by
    simp only [PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [(hpair.2.2.1 x_r (Or.inr rfl) t ht).1]
  have hode : ∀ x ∈ Set.Ioi x_r,
      deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s)) x =
        (PDE.schrodingerDispersionRoot s V_r) ^ 2 * PaleyWiener.oneSidedLaplace (w x) s := by
    intro x hx
    rw [PDE.schrodingerDispersionRoot_sq]
    exact rightExterior_laplace_ode_of_coupled hpair hV_r hreg hs_absc hx
  obtain ⟨heq, hdw⟩ := PDE.eq_cexp_neg_mul_sub_of_memLp_Ioi
    (PDE.re_schrodingerDispersionRoot_pos hs_pos V_r) hw_cont hw_c2 hode hw_l2
  rw [htrace] at heq hdw
  exact ⟨heq, hdw⟩

/-- Left exterior half-line radiation representation and Robin boundary law for a coupled
Schrödinger pair whose Laplace-transformed exterior field lies in $L^2((-\infty, x_l))$. -/
theorem leftExterior_radiation_of_coupled {x_l x_r : ℝ} {V : ℝ → ℝ → ℝ}
    {ψ_ini : ℝ → ℂ} {v w : ℝ → ℝ → ℂ} {V_l M σ₀ : ℝ}
    (hpair : IsCoupledSchrodingerPair x_l x_r V ψ_ini v w)
    (hV_l : ∀ x ∈ leftExteriorDomain x_l, ∀ t ∈ Set.Ioi (0 : ℝ), V x t = V_l)
    (hreg : HasHalfPlaneSchrodingerBounds (leftExteriorDomain x_l) w M σ₀)
    {s : ℂ} (hs_pos : 0 < s.re) (hs_absc : σ₀ < s.re)
    (hw_cont : ContinuousOn (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Iic x_l))
    (hw_c2 : ContDiffOn ℝ 2 (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Iio x_l))
    (hw_l2 : MeasureTheory.MemLp (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) 2
      (MeasureTheory.volume.restrict (Set.Iio x_l))) :
    (∀ x ∈ Set.Iic x_l, PaleyWiener.oneSidedLaplace (w x) s =
      repairedLeftExteriorLaplace (PaleyWiener.oneSidedLaplace (v x_l) s) V_l s x_l x) ∧
    derivWithin (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s) (Set.Iic x_l) x_l =
      PDE.schrodingerDispersionRoot s V_l * PaleyWiener.oneSidedLaplace (v x_l) s := by
  have htrace : PaleyWiener.oneSidedLaplace (w x_l) s = PaleyWiener.oneSidedLaplace (v x_l) s := by
    simp only [PaleyWiener.oneSidedLaplace_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [(hpair.2.2.1 x_l (Or.inl rfl) t ht).1]
  have hode : ∀ x ∈ Set.Iio x_l,
      deriv (deriv (fun y ↦ PaleyWiener.oneSidedLaplace (w y) s)) x =
        (PDE.schrodingerDispersionRoot s V_l) ^ 2 * PaleyWiener.oneSidedLaplace (w x) s := by
    intro x hx
    rw [PDE.schrodingerDispersionRoot_sq]
    exact leftExterior_laplace_ode_of_coupled hpair hV_l hreg hs_absc hx
  obtain ⟨heq, hdw⟩ := PDE.eq_cexp_pos_mul_sub_of_memLp_Iio
    (PDE.re_schrodingerDispersionRoot_pos hs_pos V_l) hw_cont hw_c2 hode hw_l2
  rw [htrace] at heq hdw
  exact ⟨heq, hdw⟩

/-! ### 4. Transparent Boundary Robin Symbol & Reduced Interior Formulation -/

/-- Laplace-domain transparent boundary Robin symbol $f(x, s)$:
equals $-\sqrt{-\mathrm{i} s + V_r}\,\widehat{v}(x_r, s)$ at $x = x_r$,
$+\sqrt{-\mathrm{i} s + V_l}\,\widehat{v}(x_l, s)$ at $x = x_l$ (when $x_l \ne x_r$), and $0$
outside $\{x_l, x_r\}$. -/
noncomputable def tbcBoundarySymbol (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ)
    (x : ℝ) (s : ℂ) : ℂ :=
  if x = x_r then -PDE.schrodingerDispersionRoot s V_r * vHat x_r s
  else if x = x_l then PDE.schrodingerDispersionRoot s V_l * vHat x_l s
  else 0

/-- Definitional unfolding of `tbcBoundarySymbol`. -/
lemma tbcBoundarySymbol_def (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (x : ℝ) (s : ℂ) :
    tbcBoundarySymbol x_l x_r V_l V_r vHat x s =
      if x = x_r then -PDE.schrodingerDispersionRoot s V_r * vHat x_r s
      else if x = x_l then PDE.schrodingerDispersionRoot s V_l * vHat x_l s
      else 0 := by rfl

/-- Evaluation of `tbcBoundarySymbol` at the right boundary $x = x_r$. -/
@[simp, grind =]
lemma tbcBoundarySymbol_right (x_l x_r V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    tbcBoundarySymbol x_l x_r V_l V_r vHat x_r s =
      -PDE.schrodingerDispersionRoot s V_r * vHat x_r s := by
  rw [tbcBoundarySymbol_def, ite_eq_left rfl]

/-- Evaluation of `tbcBoundarySymbol` at the left boundary $x = x_l$ when $x_l \ne x_r$. -/
lemma tbcBoundarySymbol_left {x_l x_r : ℝ} (hxlr : x_l ≠ x_r) (V_l V_r : ℝ)
    (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    tbcBoundarySymbol x_l x_r V_l V_r vHat x_l s =
      PDE.schrodingerDispersionRoot s V_l * vHat x_l s := by
  rw [tbcBoundarySymbol_def, ite_eq_right hxlr, ite_eq_left rfl]

/-- Vanishing of `tbcBoundarySymbol` outside $\{x_l, x_r\}$. -/
lemma tbcBoundarySymbol_of_ne {x_l x_r x : ℝ} (hxr : x ≠ x_r) (hxl : x ≠ x_l)
    (V_l V_r : ℝ) (vHat : ℝ → ℂ → ℂ) (s : ℂ) :
    tbcBoundarySymbol x_l x_r V_l V_r vHat x s = 0 := by
  rw [tbcBoundarySymbol_def, ite_eq_right hxr, ite_eq_right hxl]

/-- Reduced interior Schrödinger problem on $\Omega_{\mathrm{in}} = (x_l, x_r)$ with Bromwich
inverse-Laplace transparent boundary conditions on $\{x_l, x_r\} \times (0, \infty)$:
$\mathrm{i}\,\partial_t v + \partial_x^2 v = V v$ on $\Omega_{\mathrm{in}} \times (0, \infty)$,
$\partial_x v(x_b, t) = \mathcal{B}_\sigma(s \mapsto f(x_b, s))(t)$ on
$\{x_l, x_r\} \times (0, \infty)$, and $v(x, 0) = \psi_{\mathrm{ini}}(x)$ on
$\Omega_{\mathrm{in}}$. -/
def IsReducedInteriorTBC (x_l x_r V_l V_r σ : ℝ) (V : ℝ → ℝ → ℝ) (ψ_ini : ℝ → ℂ)
    (v : ℝ → ℝ → ℂ) : Prop :=
  (∀ x ∈ interiorDomain x_l x_r, ∀ t ∈ Set.Ioi (0 : ℝ),
    Complex.I * deriv (v x) t + deriv (fun y ↦ deriv (fun z ↦ v z t) y) x =
      (V x t : ℂ) * v x t) ∧
  (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
    deriv (fun y ↦ v y t) xb =
      bromwichHalfPlane σ
        (tbcBoundarySymbol x_l x_r V_l V_r (fun y s ↦ PaleyWiener.oneSidedLaplace (v y) s) xb)
        t) ∧
  (∀ x ∈ interiorDomain x_l x_r, v x 0 = ψ_ini x)

/-- Unfolding characterization of `IsReducedInteriorTBC`. -/
@[simp, grind =]
theorem isReducedInteriorTBC_iff {x_l x_r V_l V_r σ : ℝ} {V : ℝ → ℝ → ℝ}
    {ψ_ini : ℝ → ℂ} {v : ℝ → ℝ → ℂ} :
    IsReducedInteriorTBC x_l x_r V_l V_r σ V ψ_ini v ↔
      (∀ x ∈ interiorDomain x_l x_r, ∀ t ∈ Set.Ioi (0 : ℝ),
        Complex.I * deriv (v x) t + deriv (fun y ↦ deriv (fun z ↦ v z t) y) x =
          (V x t : ℂ) * v x t) ∧
      (∀ xb ∈ ({x_l, x_r} : Set ℝ), ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (fun y ↦ v y t) xb =
          bromwichHalfPlane σ
            (tbcBoundarySymbol x_l x_r V_l V_r (fun y s ↦ PaleyWiener.oneSidedLaplace (v y) s) xb)
            t) ∧
      (∀ x ∈ interiorDomain x_l x_r, v x 0 = ψ_ini x) := Iff.rfl

end Papers.arxiv_2403_14436
