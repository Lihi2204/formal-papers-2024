module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Competing Deterministic Growth Model on $\mathbb{Z}^2$: Core Lattice Dynamics

This module defines the discrete-time / continuous-time two-color competing deterministic growth
model on $\mathbb{Z}^2$ from `arxiv-2405.14723` (*Competing deterministic growth models in two
dimensions*, Janko Gravner and David Sivakoff):

1. **Site colors and order (`SiteColorDefs`)**: the three-valued site state
   `SiteColor` (`blue < empty < red`), linear order, and color-reversal involution `SiteColor.swap`.
2. **Lattice neighborhoods and reflections (`LatticeNeighborhoods`)**: standard unit vectors
   `unitE1`, `unitE2`, coordinate reflections `reflectX`, `reflectY`, closed lattice boxes
   `rectBox`, $\ell_1$-balls `ballL1`, 1D neighborhoods `horizNbhd`, `vertNbhd`, and the
   one-sided leftward neighborhood `leftwardNbhd`.
3. **Deterministic growth dynamics (`GrowthDynamics`)**: blue update ticks at $\mathbb{Z}_{\ge 1}$,
   red update ticks at $r \mathbb{Z}_{\ge 1}$, single-tick transition `growthTick` with coin-flip
   tie-breaking, sorted tick list `eventTimes`, time-indexed configuration `stateAt`, pre-tick
   configuration `stateJustBefore`, time monotonicity, floor-step characterizations, and exact
   color-swap / time-rescaling duality `stateAt_colorSwap_div`.
4. **Eventual states and non-vacuity witnesses (`EventualStates`)**: predicates `eventuallyBlue`,
   `eventuallyRed`, `foreverEmpty`, `eventuallyNonempty`, their discrete-time characterizations,
   and deterministic propagation / tie-breaking / blockage witnesses.

## Main declarations

- `Papers.arxiv_2405_14723.SiteColor`, `Papers.arxiv_2405_14723.SiteColor.swap`.
- `Papers.arxiv_2405_14723.unitE1`, `Papers.arxiv_2405_14723.unitE2`,
  `Papers.arxiv_2405_14723.reflectX`, `Papers.arxiv_2405_14723.reflectY`,
  `Papers.arxiv_2405_14723.rectBox`, `Papers.arxiv_2405_14723.ballL1`,
  `Papers.arxiv_2405_14723.horizNbhd`, `Papers.arxiv_2405_14723.vertNbhd`,
  `Papers.arxiv_2405_14723.leftwardNbhd`.
- `Papers.arxiv_2405_14723.isBlueTick`, `Papers.arxiv_2405_14723.isRedTick`,
  `Papers.arxiv_2405_14723.growthTick`, `Papers.arxiv_2405_14723.eventTimes`,
  `Papers.arxiv_2405_14723.stateAt`, `Papers.arxiv_2405_14723.stateJustBefore`,
  `Papers.arxiv_2405_14723.stateAt_mono_time`,
  `Papers.arxiv_2405_14723.stateAt_colorSwap_div`,
  `Papers.arxiv_2405_14723.stateJustBefore_colorSwap_div`,
  `Papers.arxiv_2405_14723.blue_at_nat_lt_of_stateJustBefore_eq_blue`,
  `Papers.arxiv_2405_14723.red_at_nat_lt_of_stateJustBefore_eq_red`.
- `Papers.arxiv_2405_14723.eventuallyBlue`,
  `Papers.arxiv_2405_14723.eventuallyRed`,
  `Papers.arxiv_2405_14723.foreverEmpty`,
  `Papers.arxiv_2405_14723.eventuallyNonempty`,
  `Papers.arxiv_2405_14723.exists_stateAt_propagation_and_tie_witness`,
  `Papers.arxiv_2405_14723.exists_stateAt_foreverEmpty_nontrivial_witness`.

## Source correspondence

Corresponds to `main.tex` (Section 1, lines 253-259, 277, 319, 325,
331, and Section 4, line 1212):
- Two-color dynamics, blue ticks $\{1, 2, \dots\}$, red ticks $\{r, 2r, \dots\}$, tie-breaking
  coins, and final configuration $\xi_\infty$ (lines 253-259): `SiteColor`, `isBlueTick`,
  `isRedTick`, `growthTick`, `eventTimes`, `stateAt`, `stateJustBefore`, `eventuallyBlue`,
  `eventuallyRed`, `foreverEmpty`, `eventuallyNonempty`.
- Neighborhoods $\mathcal{B}$, $\mathcal{R}$ (lines 277, 319, 325, 331): `ballL1`, `horizNbhd`,
  `vertNbhd`, `leftwardNbhd`, `rectBox`.
- Color-swap duality (`r ↦ 1 / r`, `B ↔ R.image Prod.swap`, line 1212): `stateAt_colorSwap_div`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

section SiteColorDefs

/-- State of a lattice site in `ℤ × ℤ`, ordered by `blue < empty < red`. -/
inductive SiteColor : Type | blue | empty | red deriving DecidableEq, Repr

/-- `SiteColor` has three elements (`blue`, `empty`, `red`). -/
instance : Fintype SiteColor := ⟨{.blue, .empty, .red}, fun c ↦ by cases c <;> simp⟩

/-- Canonical order-preserving embedding of `SiteColor` into `ℕ` (`blue ↦ 0`, `empty ↦ 1`,
`red ↦ 2`). -/
def SiteColor.toNat : SiteColor → ℕ | .blue => 0 | .empty => 1 | .red => 2

/-- Injectivity of `SiteColor.toNat`. -/
lemma SiteColor.toNat_injective : Function.Injective SiteColor.toNat := fun a b h ↦ by
  cases a <;> cases b <;> simp_all [SiteColor.toNat]

/-- Canonical linear order `blue < empty < red` on `SiteColor` (with blue minimal and red
maximal for monotonicity of competing growth). -/
instance : LinearOrder SiteColor := LinearOrder.lift' SiteColor.toNat SiteColor.toNat_injective

lemma SiteColor.blue_lt_empty : SiteColor.blue < .empty := by decide
lemma SiteColor.empty_lt_red : SiteColor.empty < .red := by decide
@[simp] lemma SiteColor.blue_lt_red : SiteColor.blue < .red := by decide
@[simp] lemma SiteColor.blue_le (c : SiteColor) : SiteColor.blue ≤ c := by cases c <;> decide
@[simp] lemma SiteColor.le_red (c : SiteColor) : c ≤ SiteColor.red := by cases c <;> decide
@[simp] lemma SiteColor.le_blue_iff {c : SiteColor} : c ≤ .blue ↔ c = .blue := by cases c <;> decide
@[simp] lemma SiteColor.red_le_iff {c : SiteColor} : SiteColor.red ≤ c ↔ c = .red := by
  cases c <;> decide
@[simp] lemma SiteColor.lt_empty_iff {c : SiteColor} : c < .empty ↔ c = .blue := by
  cases c <;> decide
@[simp] lemma SiteColor.empty_lt_iff {c : SiteColor} : SiteColor.empty < c ↔ c = .red := by
  cases c <;> decide
@[simp] lemma SiteColor.le_empty_iff {c : SiteColor} : c ≤ .empty ↔ c ≠ .red := by
  cases c <;> decide
@[simp] lemma SiteColor.empty_le_iff {c : SiteColor} : SiteColor.empty ≤ c ↔ c ≠ .blue := by
  cases c <;> decide
lemma SiteColor.ne_empty_iff {c : SiteColor} : c ≠ .empty ↔ c = .blue ∨ c = .red := by
  cases c <;> simp

/-- Color-reversal involution swapping `blue` and `red` while fixing `empty`. -/
def SiteColor.swap : SiteColor → SiteColor | .blue => .red | .empty => .empty | .red => .blue

lemma SiteColor.swap_def (c : SiteColor) :
    c.swap = match c with | .blue => .red | .empty => .empty | .red => .blue := rfl
@[simp] lemma SiteColor.swap_blue : SiteColor.blue.swap = .red := rfl
@[simp] lemma SiteColor.swap_empty : SiteColor.empty.swap = .empty := rfl
@[simp] lemma SiteColor.swap_red : SiteColor.red.swap = .blue := rfl
@[simp] lemma SiteColor.swap_swap (c : SiteColor) : c.swap.swap = c := by cases c <;> rfl
@[simp] lemma SiteColor.swap_eq_blue_iff {c : SiteColor} : c.swap = .blue ↔ c = .red := by
  cases c <;> simp
@[simp] lemma SiteColor.swap_eq_empty_iff {c : SiteColor} : c.swap = .empty ↔ c = .empty := by
  cases c <;> simp
@[simp] lemma SiteColor.swap_eq_red_iff {c : SiteColor} : c.swap = .red ↔ c = .blue := by
  cases c <;> simp
@[simp] lemma SiteColor.swap_le_swap_iff {a b : SiteColor} : a.swap ≤ b.swap ↔ b ≤ a := by
  cases a <;> cases b <;> decide
/-- `SiteColor.swap` reverses the `blue < empty < red` order. -/
lemma SiteColor.swap_antitone : Antitone SiteColor.swap := fun _ _ h ↦ swap_le_swap_iff.mpr h
/-- `SiteColor.swap` is injective. -/
lemma SiteColor.swap_injective : Function.Injective SiteColor.swap := fun _ _ h ↦ by
  simpa using congrArg SiteColor.swap h

end SiteColorDefs

section LatticeNeighborhoods

/-- Standard unit vector `(1, 0)` on `ℤ × ℤ`. -/
def unitE1 : ℤ × ℤ := (1, 0)
/-- Standard unit vector `(0, 1)` on `ℤ × ℤ`. -/
def unitE2 : ℤ × ℤ := (0, 1)
lemma unitE1_def : unitE1 = (1, 0) := rfl
lemma unitE2_def : unitE2 = (0, 1) := rfl
/-- Reflection across the vertical axis (`(x, y) ↦ (-x, y)`). -/
def reflectX (z : ℤ × ℤ) : ℤ × ℤ := (-z.1, z.2)
/-- Reflection across the horizontal axis (`(x, y) ↦ (x, -y)`). -/
def reflectY (z : ℤ × ℤ) : ℤ × ℤ := (z.1, -z.2)
lemma reflectX_def (z : ℤ × ℤ) : reflectX z = (-z.1, z.2) := rfl
lemma reflectY_def (z : ℤ × ℤ) : reflectY z = (z.1, -z.2) := rfl
@[simp] lemma reflectX_reflectX (z : ℤ × ℤ) : reflectX (reflectX z) = z := by
  ext <;> simp [reflectX_def]
@[simp] lemma reflectY_reflectY (z : ℤ × ℤ) : reflectY (reflectY z) = z := by
  ext <;> simp [reflectY_def]
@[simp] lemma reflectX_add (u v : ℤ × ℤ) : reflectX (u + v) = reflectX u + reflectX v := by
  ext <;> simp [reflectX_def]; omega
@[simp] lemma reflectY_add (u v : ℤ × ℤ) : reflectY (u + v) = reflectY u + reflectY v := by
  ext <;> simp [reflectY_def]; omega
lemma reflectX_injective : Function.Injective reflectX :=
  Function.LeftInverse.injective reflectX_reflectX
lemma reflectY_injective : Function.Injective reflectY :=
  Function.LeftInverse.injective reflectY_reflectY

/-- Discrete closed rectangle `[xLo, xHi] × [yLo, yHi]` in `ℤ × ℤ`. -/
def rectBox (xLo xHi yLo yHi : ℤ) : Finset (ℤ × ℤ) := Finset.Icc xLo xHi ×ˢ Finset.Icc yLo yHi

lemma rectBox_def (xLo xHi yLo yHi : ℤ) :
    rectBox xLo xHi yLo yHi = Finset.Icc xLo xHi ×ˢ Finset.Icc yLo yHi := rfl

@[simp, grind =] lemma mem_rectBox_iff {xLo xHi yLo yHi : ℤ} {x : ℤ × ℤ} :
    x ∈ rectBox xLo xHi yLo yHi ↔ xLo ≤ x.1 ∧ x.1 ≤ xHi ∧ yLo ≤ x.2 ∧ x.2 ≤ yHi := by
  simp only [rectBox_def, Finset.mem_product, Finset.mem_Icc, and_assoc]

lemma rectBox_subset_rectBox {xLo xLo' xHi xHi' yLo yLo' yHi yHi' : ℤ}
    (hx1 : xLo' ≤ xLo) (hx2 : xHi ≤ xHi') (hy1 : yLo' ≤ yLo) (hy2 : yHi ≤ yHi') :
    rectBox xLo xHi yLo yHi ⊆ rectBox xLo' xHi' yLo' yHi' := fun _ hz ↦ by
  rw [mem_rectBox_iff] at hz ⊢; omega

private lemma finset_image_invol {S T : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℤ × ℤ}
    (hf : ∀ z, f (f z) = z) (hST : ∀ z ∈ S, f z ∈ T) (hTS : ∀ z ∈ T, f z ∈ S) :
    S.image f = T := by
  ext z; rw [Finset.mem_image]
  exact ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hST w hw, fun hz ↦ ⟨f z, hTS z hz, hf z⟩⟩

lemma image_swap_rectBox (xLo xHi yLo yHi : ℤ) :
    (rectBox xLo xHi yLo yHi).image Prod.swap = rectBox yLo yHi xLo xHi :=
  finset_image_invol Prod.swap_swap
    (fun _ h ↦ by rw [mem_rectBox_iff] at h ⊢; simp; omega)
    (fun _ h ↦ by rw [mem_rectBox_iff] at h ⊢; simp; omega)

lemma image_reflectX_rectBox (xLo xHi yLo yHi : ℤ) :
    (rectBox xLo xHi yLo yHi).image reflectX = rectBox (-xHi) (-xLo) yLo yHi :=
  finset_image_invol reflectX_reflectX
    (fun _ h ↦ by rw [mem_rectBox_iff] at h ⊢; simp [reflectX_def]; omega)
    (fun _ h ↦ by rw [mem_rectBox_iff] at h ⊢; simp [reflectX_def]; omega)

lemma image_reflectY_rectBox (xLo xHi yLo yHi : ℤ) :
    (rectBox xLo xHi yLo yHi).image reflectY = rectBox xLo xHi (-yHi) (-yLo) :=
  finset_image_invol reflectY_reflectY
    (fun _ h ↦ by rw [mem_rectBox_iff] at h ⊢; simp [reflectY_def]; omega)
    (fun _ h ↦ by rw [mem_rectBox_iff] at h ⊢; simp [reflectY_def]; omega)

/-- Closed `ℓ₁` lattice ball `{x ∈ ℤ × ℤ | |x.1| + |x.2| ≤ ρ}`. -/
def ballL1 (ρ : ℕ) : Finset (ℤ × ℤ) :=
  (rectBox (-(ρ : ℤ)) ρ (-(ρ : ℤ)) ρ).filter fun x ↦ x.1.natAbs + x.2.natAbs ≤ ρ
lemma ballL1_def (ρ : ℕ) : ballL1 ρ = (rectBox (-(ρ : ℤ)) ρ (-(ρ : ℤ)) ρ).filter fun x ↦
    x.1.natAbs + x.2.natAbs ≤ ρ := rfl
@[simp, grind =] lemma mem_ballL1_iff {ρ : ℕ} {x : ℤ × ℤ} :
    x ∈ ballL1 ρ ↔ x.1.natAbs + x.2.natAbs ≤ ρ := by
  simp only [ballL1_def, Finset.mem_filter, mem_rectBox_iff, and_iff_right_iff_imp]; intro; omega
lemma mem_ballL1_abs_iff {ρ : ℕ} {x : ℤ × ℤ} :
    x ∈ ballL1 ρ ↔ |x.1| + |x.2| ≤ (ρ : ℤ) := by rw [mem_ballL1_iff]; zify
lemma ballL1_mono {ρ₁ ρ₂ : ℕ} (h : ρ₁ ≤ ρ₂) : ballL1 ρ₁ ⊆ ballL1 ρ₂ := fun _ hx ↦
  mem_ballL1_iff.mpr (le_trans (mem_ballL1_iff.mp hx) h)
lemma zero_mem_ballL1 (ρ : ℕ) : (0 : ℤ × ℤ) ∈ ballL1 ρ := by simp
lemma unitE1_mem_ballL1 {ρ : ℕ} (hρ : 1 ≤ ρ) : unitE1 ∈ ballL1 ρ := by simpa [unitE1_def] using hρ
lemma unitE2_mem_ballL1 {ρ : ℕ} (hρ : 1 ≤ ρ) : unitE2 ∈ ballL1 ρ := by simpa [unitE2_def] using hρ
@[simp] lemma image_swap_ballL1 (ρ : ℕ) : (ballL1 ρ).image Prod.swap = ballL1 ρ :=
  finset_image_invol Prod.swap_swap
    (fun _ h ↦ by rw [mem_ballL1_iff] at h ⊢; simp only [Prod.fst_swap, Prod.snd_swap]; omega)
    (fun _ h ↦ by rw [mem_ballL1_iff] at h ⊢; simp only [Prod.fst_swap, Prod.snd_swap]; omega)
@[simp] lemma image_reflectX_ballL1 (ρ : ℕ) : (ballL1 ρ).image reflectX = ballL1 ρ :=
  finset_image_invol reflectX_reflectX
    (fun _ h ↦ by simpa [reflectX_def] using h) (fun _ h ↦ by simpa [reflectX_def] using h)
@[simp] lemma image_reflectY_ballL1 (ρ : ℕ) : (ballL1 ρ).image reflectY = ballL1 ρ :=
  finset_image_invol reflectY_reflectY
    (fun _ h ↦ by simpa [reflectY_def] using h) (fun _ h ↦ by simpa [reflectY_def] using h)
lemma ballL1_subset_rectBox (ρ : ℕ) : ballL1 ρ ⊆ rectBox (-(ρ : ℤ)) ρ (-(ρ : ℤ)) ρ :=
  Finset.filter_subset _ _

/-- Horizontal 1D growth neighborhood `([-τ, τ] ∩ ℤ) × {0}`. -/
def horizNbhd (τ : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(τ : ℤ)) τ ×ˢ ({0} : Finset ℤ)
lemma horizNbhd_def (τ : ℕ) : horizNbhd τ = Finset.Icc (-(τ : ℤ)) τ ×ˢ ({0} : Finset ℤ) := rfl
@[simp, grind =] lemma mem_horizNbhd_iff {τ : ℕ} {x : ℤ × ℤ} :
    x ∈ horizNbhd τ ↔ -(τ : ℤ) ≤ x.1 ∧ x.1 ≤ τ ∧ x.2 = 0 := by
  simp only [horizNbhd_def, Finset.mem_product, Finset.mem_Icc, Finset.mem_singleton, and_assoc]
/-- Vertical 1D growth neighborhood `{0} × ([-ρ, ρ] ∩ ℤ)`. -/
def vertNbhd (ρ : ℕ) : Finset (ℤ × ℤ) := ({0} : Finset ℤ) ×ˢ Finset.Icc (-(ρ : ℤ)) ρ
lemma vertNbhd_def (ρ : ℕ) : vertNbhd ρ = ({0} : Finset ℤ) ×ˢ Finset.Icc (-(ρ : ℤ)) ρ := rfl
@[simp, grind =] lemma mem_vertNbhd_iff {ρ : ℕ} {x : ℤ × ℤ} :
    x ∈ vertNbhd ρ ↔ x.1 = 0 ∧ -(ρ : ℤ) ≤ x.2 ∧ x.2 ≤ ρ := by
  simp only [vertNbhd_def, Finset.mem_product, Finset.mem_singleton, Finset.mem_Icc]
@[simp] lemma image_reflectX_horizNbhd (τ : ℕ) : (horizNbhd τ).image reflectX = horizNbhd τ :=
  finset_image_invol reflectX_reflectX
    (fun _ h ↦ by rw [mem_horizNbhd_iff] at h ⊢; simp [reflectX_def]; omega)
    (fun _ h ↦ by rw [mem_horizNbhd_iff] at h ⊢; simp [reflectX_def]; omega)
@[simp] lemma image_reflectY_horizNbhd (τ : ℕ) : (horizNbhd τ).image reflectY = horizNbhd τ :=
  finset_image_invol reflectY_reflectY
    (fun _ h ↦ by rw [mem_horizNbhd_iff] at h ⊢; simp [reflectY_def]; omega)
    (fun _ h ↦ by rw [mem_horizNbhd_iff] at h ⊢; simp [reflectY_def]; omega)
@[simp] lemma image_swap_horizNbhd (τ : ℕ) : (horizNbhd τ).image Prod.swap = vertNbhd τ :=
  finset_image_invol Prod.swap_swap
    (fun _ h ↦ by rw [mem_horizNbhd_iff] at h; rw [mem_vertNbhd_iff]; simp; omega)
    (fun _ h ↦ by rw [mem_vertNbhd_iff] at h; rw [mem_horizNbhd_iff]; simp; omega)
@[simp] lemma image_swap_vertNbhd (ρ : ℕ) : (vertNbhd ρ).image Prod.swap = horizNbhd ρ :=
  finset_image_invol Prod.swap_swap
    (fun _ h ↦ by rw [mem_vertNbhd_iff] at h; rw [mem_horizNbhd_iff]; simp; omega)
    (fun _ h ↦ by rw [mem_horizNbhd_iff] at h; rw [mem_vertNbhd_iff]; simp; omega)
lemma horizNbhd_subset_ballL1 (τ : ℕ) : horizNbhd τ ⊆ ballL1 τ := fun _ h ↦ by
  rw [mem_horizNbhd_iff] at h; rw [mem_ballL1_iff]; omega
lemma vertNbhd_subset_ballL1 (ρ : ℕ) : vertNbhd ρ ⊆ ballL1 ρ := fun _ h ↦ by
  rw [mem_vertNbhd_iff] at h; rw [mem_ballL1_iff]; omega
lemma horizNbhd_subset_rectBox (τ : ℕ) : horizNbhd τ ⊆ rectBox (-(τ : ℤ)) τ 0 0 := fun _ h ↦ by
  rw [mem_horizNbhd_iff] at h; rw [mem_rectBox_iff]; omega
lemma vertNbhd_subset_rectBox (ρ : ℕ) : vertNbhd ρ ⊆ rectBox 0 0 (-(ρ : ℤ)) ρ := fun _ h ↦ by
  rw [mem_vertNbhd_iff] at h; rw [mem_rectBox_iff]; omega

/-- Leftward one-step neighborhood `{unitE1}` (`(x, y)` sees `(x + 1, y)`). -/
def leftwardNbhd : Finset (ℤ × ℤ) := {unitE1}
lemma leftwardNbhd_def : leftwardNbhd = {unitE1} := rfl
@[simp, grind =] lemma mem_leftwardNbhd_iff {x : ℤ × ℤ} :
    x ∈ leftwardNbhd ↔ x = unitE1 := Finset.mem_singleton
@[simp] lemma image_reflectY_leftwardNbhd : leftwardNbhd.image reflectY = leftwardNbhd := by
  ext z; simp [leftwardNbhd_def, reflectY_def, unitE1_def]
lemma leftwardNbhd_subset_horizNbhd {τ : ℕ} (hτ : 1 ≤ τ) : leftwardNbhd ⊆ horizNbhd τ := fun _ hz ↦
  by rw [mem_leftwardNbhd_iff] at hz; subst hz; rw [mem_horizNbhd_iff, unitE1_def]; omega
lemma leftwardNbhd_subset_ballL1 {ρ : ℕ} (hρ : 1 ≤ ρ) : leftwardNbhd ⊆ ballL1 ρ :=
  fun z hz ↦ by rw [mem_leftwardNbhd_iff] at hz; subst hz; exact unitE1_mem_ballL1 hρ
lemma leftwardNbhd_subset_rectBox : leftwardNbhd ⊆ rectBox (-1) 1 0 0 := fun z hz ↦ by
  rw [mem_leftwardNbhd_iff] at hz; subst hz; rw [mem_rectBox_iff, unitE1_def]; omega

end LatticeNeighborhoods

section GrowthDynamics

/-- Blue update tick times `{1, 2, 3, ...}`. -/
def isBlueTick (τ : ℝ) : Prop := ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = τ

/-- Red update tick times `{r, 2 * r, 3 * r, ...}`. -/
def isRedTick (r τ : ℝ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * r = τ

lemma isBlueTick_def (τ : ℝ) : isBlueTick τ ↔ ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) = τ := Iff.rfl
lemma isRedTick_def (r τ : ℝ) : isRedTick r τ ↔ ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) * r = τ := Iff.rfl
lemma isBlueTick_nat {n : ℕ} (hn : 1 ≤ n) : isBlueTick (n : ℝ) := ⟨n, hn, rfl⟩
lemma isRedTick_nat (r : ℝ) {k : ℕ} (hk : 1 ≤ k) : isRedTick r ((k : ℝ) * r) := ⟨k, hk, rfl⟩
lemma isBlueTick.pos {τ : ℝ} (h : isBlueTick τ) : 0 < τ := by rcases h with ⟨_, _, rfl⟩; positivity
lemma isRedTick.pos {r τ : ℝ} (hr : 0 < r) (h : isRedTick r τ) : 0 < τ := by
  rcases h with ⟨_, _, rfl⟩; positivity
@[simp] lemma not_isBlueTick_zero : ¬ isBlueTick 0 := by
  rintro ⟨n, hn, h⟩; have h1 : (1 : ℝ) ≤ n := (by exact_mod_cast hn); linarith
@[simp] lemma not_isRedTick_zero {r : ℝ} (hr : 0 < r) : ¬ isRedTick r 0 := by
  rintro ⟨k, hk, h⟩; have h1 : (1 : ℝ) ≤ k := (by exact_mod_cast hk)
  have : 0 < (k : ℝ) * r := mul_pos (by linarith) hr; linarith

/-- Single-tick deterministic update rule at time `τ`. -/
noncomputable def growthTick (B R : Finset (ℤ × ℤ)) (r : ℝ) (coin : ℤ × ℤ → Bool)
    (τ : ℝ) (σ : ℤ × ℤ → SiteColor) (x : ℤ × ℤ) : SiteColor := by
  classical exact if σ x ≠ .empty then σ x
  else if (isBlueTick τ ∧ ∃ b ∈ B, σ (x + b) = .blue) ∧
      (isRedTick r τ ∧ ∃ y ∈ R, σ (x + y) = .red) then (if coin x then .red else .blue)
  else if isBlueTick τ ∧ ∃ b ∈ B, σ (x + b) = .blue then .blue
  else if isRedTick r τ ∧ ∃ y ∈ R, σ (x + y) = .red then .red else .empty

lemma growthTick_def (B R : Finset (ℤ × ℤ)) (r : ℝ) (coin : ℤ × ℤ → Bool)
    (τ : ℝ) (σ : ℤ × ℤ → SiteColor) (x : ℤ × ℤ) : growthTick B R r coin τ σ x = by
  classical exact if σ x ≠ .empty then σ x
  else if (isBlueTick τ ∧ ∃ b ∈ B, σ (x + b) = .blue) ∧
      (isRedTick r τ ∧ ∃ y ∈ R, σ (x + y) = .red) then (if coin x then .red else .blue)
  else if isBlueTick τ ∧ ∃ b ∈ B, σ (x + b) = .blue then .blue
  else if isRedTick r τ ∧ ∃ y ∈ R, σ (x + y) = .red then .red else .empty := rfl

lemma growthTick_of_ne_empty {B R : Finset (ℤ × ℤ)} {r : ℝ} {coin : ℤ × ℤ → Bool} {τ : ℝ}
    {σ : ℤ × ℤ → SiteColor} {x : ℤ × ℤ} (hx : σ x ≠ .empty) :
    growthTick B R r coin τ σ x = σ x := by
  classical rw [growthTick_def, ite_eq_left]; exact fun h ↦ absurd h hx
@[simp] lemma growthTick_of_blue {B R : Finset (ℤ × ℤ)} {r : ℝ} {coin : ℤ × ℤ → Bool} {τ : ℝ}
    {σ : ℤ × ℤ → SiteColor} {x : ℤ × ℤ} (hx : σ x = .blue) :
    growthTick B R r coin τ σ x = .blue := by rw [growthTick_of_ne_empty (by simp [hx]), hx]
@[simp] lemma growthTick_of_red {B R : Finset (ℤ × ℤ)} {r : ℝ} {coin : ℤ × ℤ → Bool} {τ : ℝ}
    {σ : ℤ × ℤ → SiteColor} {x : ℤ × ℤ} (hx : σ x = .red) :
    growthTick B R r coin τ σ x = .red := by rw [growthTick_of_ne_empty (by simp [hx]), hx]

lemma growthTick_eq_blue_iff {B R : Finset (ℤ × ℤ)} {r : ℝ} {coin : ℤ × ℤ → Bool} {τ : ℝ}
    {σ : ℤ × ℤ → SiteColor} {x : ℤ × ℤ} : growthTick B R r coin τ σ x = .blue ↔
      σ x = .blue ∨ (σ x = .empty ∧ isBlueTick τ ∧ (∃ b ∈ B, σ (x + b) = .blue) ∧
        (¬ (isRedTick r τ ∧ ∃ y ∈ R, σ (x + y) = .red) ∨ coin x = false)) := by
  classical rw [growthTick_def]; cases hσ : σ x <;> [simp; (split_ifs <;> simp_all); simp]

lemma growthTick_eq_red_iff {B R : Finset (ℤ × ℤ)} {r : ℝ} {coin : ℤ × ℤ → Bool} {τ : ℝ}
    {σ : ℤ × ℤ → SiteColor} {x : ℤ × ℤ} : growthTick B R r coin τ σ x = .red ↔
      σ x = .red ∨ (σ x = .empty ∧ isRedTick r τ ∧ (∃ y ∈ R, σ (x + y) = .red) ∧
        (¬ (isBlueTick τ ∧ ∃ b ∈ B, σ (x + b) = .blue) ∨ coin x = true)) := by
  classical rw [growthTick_def]; cases hσ : σ x <;> [simp; (split_ifs <;> simp_all); simp]

lemma growthTick_eq_empty_iff {B R : Finset (ℤ × ℤ)} {r : ℝ} {coin : ℤ × ℤ → Bool} {τ : ℝ}
    {σ : ℤ × ℤ → SiteColor} {x : ℤ × ℤ} : growthTick B R r coin τ σ x = .empty ↔
      σ x = .empty ∧ ¬ (isBlueTick τ ∧ ∃ b ∈ B, σ (x + b) = .blue) ∧
        ¬ (isRedTick r τ ∧ ∃ y ∈ R, σ (x + y) = .red) := by
  classical rw [growthTick_def]; cases hσ : σ x <;> [simp; (split_ifs <;> simp_all); simp]

lemma growthTick_of_not_tick (B R : Finset (ℤ × ℤ)) (r : ℝ) (coin : ℤ × ℤ → Bool)
    {τ : ℝ} (hb : ¬ isBlueTick τ) (hr : ¬ isRedTick r τ) (σ : ℤ × ℤ → SiteColor) :
    growthTick B R r coin τ σ = σ := by
  ext x; classical rw [growthTick_def]; split_ifs <;> simp_all

/-- Single-tick monotonicity in the pre-tick configuration (`blue ≤ empty ≤ red`). -/
lemma growthTick_mono_config (B R : Finset (ℤ × ℤ)) (r : ℝ) (coin : ℤ × ℤ → Bool) (τ : ℝ)
    {σ₁ σ₂ : ℤ × ℤ → SiteColor} (hσ : σ₁ ≤ σ₂) :
    growthTick B R r coin τ σ₁ ≤ growthTick B R r coin τ σ₂ := by
  intro x; by_cases h1b : growthTick B R r coin τ σ₁ x = .blue; · simp [h1b]
  by_cases h2r : growthTick B R r coin τ σ₂ x = .red; · simp [h2r]
  by_cases h1r : growthTick B R r coin τ σ₁ x = .red
  · rw [growthTick_eq_red_iff] at h1r; exfalso; apply h2r; rw [growthTick_eq_red_iff]
    rcases h1r with hσ1r | ⟨hσ1e, hrt, ⟨y, hyR, hσ1y⟩, htie⟩
    · exact Or.inl (SiteColor.red_le_iff.mp (hσ1r ▸ hσ x))
    · cases h2x : σ₂ x <;> [exact absurd (hσ1e ▸ h2x ▸ hσ x) (by simp);
        exact Or.inr ⟨rfl, hrt, ⟨y, hyR, SiteColor.red_le_iff.mp (hσ1y ▸ hσ (x + y))⟩,
          htie.imp_left fun hnb ⟨hbt, b, hbB, hσ2b⟩ ↦
            hnb ⟨hbt, b, hbB, SiteColor.le_blue_iff.mp (hσ2b ▸ hσ (x + b))⟩⟩; exact Or.inl rfl]
  have h1e : growthTick B R r coin τ σ₁ x = .empty := by
    cases h : growthTick B R r coin τ σ₁ x <;> simp_all
  rw [growthTick_eq_empty_iff] at h1e
  by_cases h2b : growthTick B R r coin τ σ₂ x = .blue
  · rw [growthTick_eq_blue_iff] at h2b; exfalso
    rcases h2b with hσ2b | ⟨_, hbt, ⟨b, hbB, hσ2b⟩, _⟩
    · exact absurd (h1e.1 ▸ hσ2b ▸ hσ x) (by simp)
    · exact h1e.2.1 ⟨hbt, b, hbB, SiteColor.le_blue_iff.mp (hσ2b ▸ hσ (x + b))⟩
  have h2e : growthTick B R r coin τ σ₂ x = .empty := by
    cases h : growthTick B R r coin τ σ₂ x <;> simp_all
  rw [h2e, growthTick_eq_empty_iff.mpr h1e]

/-- Single-tick monotonicity in the tie-breaking coin (`false < true`, favoring blue -> red). -/
lemma growthTick_mono_coin (B R : Finset (ℤ × ℤ)) (r : ℝ) {coin₁ coin₂ : ℤ × ℤ → Bool}
    (hc : coin₁ ≤ coin₂) (τ : ℝ) (σ : ℤ × ℤ → SiteColor) :
    growthTick B R r coin₁ τ σ ≤ growthTick B R r coin₂ τ σ := by
  intro x; classical rw [growthTick_def, growthTick_def]
  cases hc1 : coin₁ x <;> cases hc2 : coin₂ x <;>
    [exact le_rfl; (split_ifs <;> simp_all); exact absurd (hc x) (by simp [hc1, hc2]); exact le_rfl]

/-- Sorted list of blue and red update event times in `(0, t]`. -/
noncomputable def eventTimes (r t : ℝ) : List ℝ := by
  classical exact ((Finset.Icc 1 ⌊t⌋₊).image (fun n : ℕ ↦ (n : ℝ)) ∪
    (Finset.Icc 1 ⌊t / r⌋₊).image (fun k : ℕ ↦ (k : ℝ) * r)).sort (· ≤ ·)

lemma eventTimes_def (r t : ℝ) : eventTimes r t = by
  classical exact ((Finset.Icc 1 ⌊t⌋₊).image (fun n : ℕ ↦ (n : ℝ)) ∪
    (Finset.Icc 1 ⌊t / r⌋₊).image (fun k : ℕ ↦ (k : ℝ) * r)).sort (· ≤ ·) := rfl

lemma eventTimes_pairwise_lt (r t : ℝ) : (eventTimes r t).Pairwise (· < ·) := by
  classical rw [eventTimes_def]; exact (Finset.sortedLT_sort _).pairwise
lemma eventTimes_nodup (r t : ℝ) : (eventTimes r t).Nodup := (eventTimes_pairwise_lt r t).nodup

lemma mem_eventTimes_iff_le {r : ℝ} (hr : 0 < r) {t τ : ℝ} :
    τ ∈ eventTimes r t ↔ τ ≤ t ∧ (isBlueTick τ ∨ isRedTick r τ) := by
  classical rw [eventTimes_def, Finset.mem_sort, Finset.mem_union, Finset.mem_image,
    Finset.mem_image]; constructor
  · rintro (⟨n, hn, rfl⟩ | ⟨k, hk, rfl⟩) <;> rw [Finset.mem_Icc] at *
    · have ht0 : 0 ≤ t := by_contra fun ht ↦ by
        have := Nat.floor_of_nonpos (not_le.mp ht).le; omega
      exact ⟨(Nat.le_floor_iff ht0).mp hn.2, Or.inl ⟨n, hn.1, rfl⟩⟩
    · have ht0 : 0 ≤ t / r := by_contra fun ht ↦ by
        have := Nat.floor_of_nonpos (not_le.mp ht).le; omega
      exact ⟨(le_div_iff₀ hr).mp ((Nat.le_floor_iff ht0).mp hk.2), Or.inr ⟨k, hk.1, rfl⟩⟩
  · rintro ⟨hle, ⟨n, hn, rfl⟩ | ⟨k, hk, rfl⟩⟩
    · exact Or.inl ⟨n, Finset.mem_Icc.mpr ⟨hn, Nat.le_floor hle⟩, rfl⟩
    · exact Or.inr ⟨k, Finset.mem_Icc.mpr ⟨hk, Nat.le_floor ((le_div_iff₀ hr).mpr hle)⟩, rfl⟩

@[simp] lemma eventTimes_zero (r : ℝ) : eventTimes r 0 = [] := by
  classical simp [eventTimes_def, Nat.floor_zero]
lemma eventTimes_of_nonpos {r t : ℝ} (hr : 0 < r) (ht : t ≤ 0) : eventTimes r t = [] := by
  rw [List.eq_nil_iff_forall_not_mem]; intro τ hτ; rw [mem_eventTimes_iff_le hr] at hτ
  exact hτ.2.elim (fun h ↦ by linarith [h.pos]) (fun h ↦ by linarith [h.pos hr])
lemma le_of_mem_eventTimes {r : ℝ} (hr : 0 < r) {t τ : ℝ} (hτ : τ ∈ eventTimes r t) : τ ≤ t :=
  ((mem_eventTimes_iff_le hr).mp hτ).1
lemma pos_of_mem_eventTimes {r : ℝ} (hr : 0 < r) {t τ : ℝ} (hτ : τ ∈ eventTimes r t) : 0 < τ :=
  ((mem_eventTimes_iff_le hr).mp hτ).2.elim (fun h ↦ h.pos) (fun h ↦ h.pos hr)

private lemma list_filter_append_of_pairwise {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    (P : ℝ → Bool) (hP : ∀ a b, a ≤ b → P b = true → P a = true) :
    l.filter P ++ l.filter (fun x ↦ !P x) = l := by
  induction l with
  | nil => simp
  | cons a xs ih =>
    rw [List.pairwise_cons] at hl; by_cases ha : P a = true
    · simp [ha, ih hl.2]
    · have hxs : ∀ b ∈ xs, P b = false := fun b hb ↦
        Bool.eq_false_iff.mpr fun hPb ↦ ha (hP a b (hl.1 b hb) hPb)
      have ha' : P a = false := Bool.eq_false_iff.mpr ha
      have hf1 : xs.filter P = [] := List.filter_eq_nil_iff.mpr fun b hb ↦ by simp [hxs b hb]
      have hf2 : xs.filter (fun x ↦ !P x) = xs :=
        List.filter_eq_self.mpr fun b hb ↦ by simp [hxs b hb]
      simp [ha', hf1, hf2]

lemma eventTimes_append_of_le {r t₁ t₂ : ℝ} (hr : 0 < r) (ht : t₁ ≤ t₂) :
    ∃ tail : List ℝ, (∀ τ ∈ tail, t₁ < τ) ∧ eventTimes r t₂ = eventTimes r t₁ ++ tail := by
  classical refine ⟨(eventTimes r t₂).filter (fun τ ↦ decide (t₁ < τ)),
    fun τ hτ ↦ by simpa using (List.mem_filter.mp hτ).2, ?_⟩
  have hprefix : eventTimes r t₁ = (eventTimes r t₂).filter (fun τ ↦ decide (τ ≤ t₁)) := by
    apply (eventTimes_pairwise_lt r t₁).eq_of_mem_iff ((eventTimes_pairwise_lt r t₂).filter _)
    intro τ; simp only [List.mem_filter, decide_eq_true_eq, mem_eventTimes_iff_le hr]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨le_trans h1 ht, h2⟩, h1⟩, fun ⟨⟨_, h2⟩, h1⟩ ↦ ⟨h1, h2⟩⟩
  rw [hprefix, show (fun τ ↦ decide (t₁ < τ)) = (fun τ ↦ !decide (τ ≤ t₁)) from
    funext fun τ ↦ by by_cases h : τ ≤ t₁ <;> [simp [h, not_lt.mpr h]; simp [h, not_le.mp h]]]
  exact (list_filter_append_of_pairwise ((eventTimes_pairwise_lt r t₂).imp le_of_lt)
    (fun τ ↦ decide (τ ≤ t₁)) fun _ _ hab hb ↦
      decide_eq_true (le_trans hab (of_decide_eq_true hb))).symm

lemma eventTimes_filter_lt_append {r t : ℝ} (hr : 0 < r) (htick : isBlueTick t ∨ isRedTick r t) :
    eventTimes r t = (eventTimes r t).filter (fun τ ↦ decide (τ < t)) ++ [t] := by
  classical
  have htail : (eventTimes r t).filter (fun τ ↦ !decide (τ < t)) = [t] := by
    apply ((eventTimes_pairwise_lt r t).filter _).eq_of_mem_iff (List.pairwise_singleton _ _)
    intro τ; simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_lt, List.mem_singleton, mem_eventTimes_iff_le hr]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ le_antisymm h1 h2, by rintro rfl; exact ⟨⟨le_rfl, htick⟩, le_rfl⟩⟩
  rw [← htail]
  exact (list_filter_append_of_pairwise ((eventTimes_pairwise_lt r t).imp le_of_lt)
    (fun τ ↦ decide (τ < t)) fun _ _ hab hb ↦
      decide_eq_true (lt_of_le_of_lt hab (of_decide_eq_true hb))).symm

lemma eventTimes_filter_lt_eq_self {r t : ℝ} (hr : 0 < r) (hb : ¬ isBlueTick t)
    (hr' : ¬ isRedTick r t) :
    (eventTimes r t).filter (fun τ ↦ decide (τ < t)) = eventTimes r t := by
  rw [List.filter_eq_self]; intro τ hτ; simp only [decide_eq_true_eq]
  rw [mem_eventTimes_iff_le hr] at hτ
  exact lt_of_le_of_ne hτ.1 fun heq ↦ (heq ▸ hτ.2).elim hb hr'

/-- Configuration of `ℤ × ℤ` at time `t` from initial state `ω` and coins `coin`. -/
noncomputable def stateAt (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) : ℤ × ℤ → SiteColor :=
  (eventTimes r t).foldl (fun σ τ ↦ growthTick B R r coin τ σ) ω

/-- Configuration just before time `t` (folding over ticks strictly less than `t`). -/
noncomputable def stateJustBefore (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) : ℤ × ℤ → SiteColor :=
  (by
    classical
    exact ((eventTimes r t).filter (fun τ ↦ decide (τ < t))).foldl
      (fun σ τ ↦ growthTick B R r coin τ σ) ω)

lemma stateAt_def (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B R r ω coin t = (eventTimes r t).foldl (fun σ τ ↦ growthTick B R r coin τ σ) ω := rfl

lemma stateJustBefore_def (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) : stateJustBefore B R r ω coin t =
  (by
    classical
    exact ((eventTimes r t).filter (fun τ ↦ decide (τ < t))).foldl
      (fun σ τ ↦ growthTick B R r coin τ σ) ω) := rfl

@[simp] lemma stateAt_zero (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) : stateAt B R r ω coin 0 = ω := by simp [stateAt_def]

lemma stateAt_of_nonpos (B R : Finset (ℤ × ℤ)) {r : ℝ} (hr : 0 < r) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) {t : ℝ} (ht : t ≤ 0) : stateAt B R r ω coin t = ω := by
  rw [stateAt_def, eventTimes_of_nonpos hr ht, List.foldl_nil]

lemma stateAt_eq_growthTick_stateJustBefore (B R : Finset (ℤ × ℤ)) {r : ℝ} (hr : 0 < r)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B R r ω coin t = growthTick B R r coin t (stateJustBefore B R r ω coin t) := by
  classical rw [stateAt_def, stateJustBefore_def]
  by_cases htick : isBlueTick t ∨ isRedTick r t
  · nth_rw 1 [eventTimes_filter_lt_append hr htick]; simp [List.foldl_append]
  · push Not at htick
    rw [eventTimes_filter_lt_eq_self hr htick.1 htick.2,
      growthTick_of_not_tick B R r coin htick.1 htick.2]

private lemma foldl_growthTick_of_ne_empty (B R : Finset (ℤ × ℤ)) (r : ℝ) (coin : ℤ × ℤ → Bool) :
    ∀ (l : List ℝ) (σ : ℤ × ℤ → SiteColor) (x : ℤ × ℤ),
      σ x ≠ .empty → (l.foldl (fun σ' τ ↦ growthTick B R r coin τ σ') σ) x = σ x
  | [], _, _, _ => rfl
  | τ :: rest, σ, x, hx => by
    have hx' := growthTick_of_ne_empty (B := B) (R := R) (r := r) (coin := coin) (τ := τ) hx
    rw [List.foldl_cons, foldl_growthTick_of_ne_empty B R r coin rest _ x (hx'.symm ▸ hx), hx']

/-- Nonempty sites remain permanently frozen as time increases. -/
theorem stateAt_mono_time {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r) {ω : ℤ × ℤ → SiteColor}
    {coin : ℤ × ℤ → Bool} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {x : ℤ × ℤ}
    (hne : stateAt B R r ω coin t₁ x ≠ .empty) :
    stateAt B R r ω coin t₂ x = stateAt B R r ω coin t₁ x := by
  obtain ⟨tail, _, heq⟩ := eventTimes_append_of_le hr ht; rw [stateAt_def, heq, List.foldl_append]
  exact foldl_growthTick_of_ne_empty B R r coin tail _ x hne

private lemma eventTimes_filter_lt_split {r s t : ℝ} (hr : 0 < r) (hst : s < t) :
    ∃ mid : List ℝ, (∀ τ ∈ mid, s < τ ∧ τ < t) ∧
      (eventTimes r t).filter (fun τ ↦ decide (τ < t)) = eventTimes r s ++ mid := by
  classical obtain ⟨tail, htail, heq⟩ := eventTimes_append_of_le hr hst.le
  refine ⟨tail.filter (fun τ ↦ decide (τ < t)), fun τ hτ ↦ by
    rw [List.mem_filter, decide_eq_true_eq] at hτ; exact ⟨htail τ hτ.1, hτ.2⟩, ?_⟩
  rw [heq, List.filter_append]; congr 1; rw [List.filter_eq_self]; intro τ hτ
  simpa only [decide_eq_true_eq] using lt_of_le_of_lt (le_of_mem_eventTimes hr hτ) hst

lemma stateJustBefore_eq_stateAt_of_ne_empty {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {s t : ℝ} (hst : s < t) {x : ℤ × ℤ}
    (hne : stateAt B R r ω coin s x ≠ .empty) :
    stateJustBefore B R r ω coin t x = stateAt B R r ω coin s x := by
  obtain ⟨mid, _, hfilt⟩ := eventTimes_filter_lt_split hr hst
  rw [stateJustBefore_def, hfilt, List.foldl_append]
  exact foldl_growthTick_of_ne_empty B R r coin mid _ x hne

private lemma foldl_growthTick_eq_of_not_tick (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (coin : ℤ × ℤ → Bool) (c : SiteColor) (hc : c = .blue ∨ c = .red) :
    ∀ (l : List ℝ) (σ : ℤ × ℤ → SiteColor) (x : ℤ × ℤ),
      (∀ τ ∈ l, (c = .blue → ¬ isBlueTick τ) ∧ (c = .red → ¬ isRedTick r τ)) →
      (l.foldl (fun σ' τ ↦ growthTick B R r coin τ σ') σ) x = c → σ x = c
  | [], _, _, _, h => h
  | τ :: rest, σ, x, hl, h => by
    have hstep := foldl_growthTick_eq_of_not_tick B R r coin c hc rest _
      x (fun u hu ↦ hl u (List.mem_cons_of_mem τ hu)) (by simpa [List.foldl_cons] using h)
    rcases hc with rfl | rfl
    · rw [growthTick_eq_blue_iff] at hstep
      exact hstep.elim id fun h' ↦ absurd h'.2.1 ((hl τ List.mem_cons_self).1 rfl)
    · rw [growthTick_eq_red_iff] at hstep
      exact hstep.elim id fun h' ↦ absurd h'.2.1 ((hl τ List.mem_cons_self).2 rfl)

private lemma isBlueTick_div_iff {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    isBlueTick (τ / r) ↔ isRedTick r τ :=
  ⟨fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by rw [h, div_mul_cancel₀ _ hr.ne']⟩,
   fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [← h, mul_div_cancel_right₀ _ hr.ne']⟩⟩

private lemma isRedTick_div_iff {r : ℝ} (hr : 0 < r) (τ : ℝ) :
    isRedTick (1 / r) (τ / r) ↔ isBlueTick τ :=
  ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by have h' := congrArg (· * r) h; simpa [mul_assoc, hr.ne'] using h'⟩,
   fun ⟨n, hn, h⟩ ↦ ⟨n, hn, by rw [← h, mul_one_div]⟩⟩

private lemma eventTimes_div {r : ℝ} (hr : 0 < r) (t : ℝ) :
    eventTimes (1 / r) (t / r) = (eventTimes r t).map (· / r) := by
  apply (eventTimes_pairwise_lt (1 / r) (t / r)).eq_of_mem_iff (List.pairwise_map.mpr
    ((eventTimes_pairwise_lt r t).imp fun h ↦ div_lt_div_of_pos_right h hr))
  intro τ'; rw [mem_eventTimes_iff_le (one_div_pos.mpr hr), List.mem_map]; constructor
  · rintro ⟨hle, ht⟩; refine ⟨τ' * r, (mem_eventTimes_iff_le hr).mpr ⟨(le_div_iff₀ hr).mp hle,
      ht.elim (fun h ↦ Or.inr ((isBlueTick_div_iff hr (τ' * r)).mp (by simpa [hr.ne'] using h)))
        (fun h ↦ Or.inl ((isRedTick_div_iff hr (τ' * r)).mp (by simpa [hr.ne'] using h)))⟩,
      mul_div_cancel_right₀ _ hr.ne'⟩
  · rintro ⟨τ, hτ, rfl⟩; rw [mem_eventTimes_iff_le hr] at hτ
    exact ⟨div_le_div_of_nonneg_right hτ.1 hr.le, hτ.2.elim
      (fun h ↦ Or.inr ((isRedTick_div_iff hr τ).mpr h))
      (fun h ↦ Or.inl ((isBlueTick_div_iff hr τ).mpr h))⟩

private lemma foldl_growthTick_colorSwap_div {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    (coin : ℤ × ℤ → Bool) (l : List ℝ) (σ : ℤ × ℤ → SiteColor) :
    (l.map (· / r)).foldl (fun σ' τ' ↦ growthTick (R.image Prod.swap) (B.image Prod.swap)
      (1 / r) (fun w ↦ !coin w.swap) τ' σ') (fun w ↦ (σ w.swap).swap) =
    fun w ↦ ((l.foldl (fun σ' τ ↦ growthTick B R r coin τ σ') σ) w.swap).swap := by
  have htick : ∀ τ σ' z, growthTick (R.image Prod.swap) (B.image Prod.swap) (1 / r)
      (fun w ↦ !coin w.swap) (τ / r) (fun w ↦ (σ' w.swap).swap) z.swap =
      (growthTick B R r coin τ σ' z).swap := by
    intro τ σ' z; classical rw [growthTick_def, growthTick_def]
    have hB : (∃ b' ∈ R.image Prod.swap, (σ' (z.swap + b').swap).swap = .blue) ↔
        (∃ y ∈ R, σ' (z + y) = .red) := by
      constructor
      · rintro ⟨_, hb', h⟩; rcases Finset.mem_image.mp hb' with ⟨y, hy, rfl⟩
        exact ⟨y, hy, by simpa [Prod.swap_add] using h⟩
      · rintro ⟨y, hy, h⟩
        exact ⟨y.swap, Finset.mem_image_of_mem _ hy, by simpa [Prod.swap_add] using h⟩
    have hR : (∃ y' ∈ B.image Prod.swap, (σ' (z.swap + y').swap).swap = .red) ↔
        (∃ b ∈ B, σ' (z + b) = .blue) := by
      constructor
      · rintro ⟨_, hy', h⟩; rcases Finset.mem_image.mp hy' with ⟨b, hbB, rfl⟩
        exact ⟨b, hbB, by simpa [Prod.swap_add] using h⟩
      · rintro ⟨b, hbB, h⟩
        exact ⟨b.swap, Finset.mem_image_of_mem _ hbB, by simpa [Prod.swap_add] using h⟩
    cases hσ : σ' z
    · simp [hσ]
    · simp only [hσ, SiteColor.swap_empty, ne_eq, not_true_eq_false, ↓reduceIte, Prod.swap_swap,
        hB, hR]
      rw [isBlueTick_div_iff hr τ, isRedTick_div_iff hr τ]
      split_ifs <;> simp_all
    · simp [hσ]
  induction l generalizing σ with
  | nil => rfl
  | cons τ _ ih =>
    simp only [List.map_cons, List.foldl_cons]
    rw [show growthTick (R.image Prod.swap) (B.image Prod.swap) (1 / r) (fun w ↦ !coin w.swap)
        (τ / r) (fun w ↦ (σ w.swap).swap) = fun w ↦ (growthTick B R r coin τ σ w.swap).swap from
        funext fun w ↦ by simpa using htick τ σ w.swap, ih]

/-- Exact color-swap and time-rescaling duality (`r ↦ 1 / r`, `t ↦ t / r`, `B ↔ R.image swap`). -/
theorem stateAt_colorSwap_div {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (t : ℝ) (x : ℤ × ℤ) :
    stateAt (R.image Prod.swap) (B.image Prod.swap) (1 / r)
      (fun z ↦ (ω z.swap).swap) (fun z ↦ !coin z.swap) (t / r) x.swap =
      (stateAt B R r ω coin t x).swap := by
  rw [stateAt_def, stateAt_def, eventTimes_div hr, foldl_growthTick_colorSwap_div hr]
  simp

/-- Color-swap and time-rescaling duality for `stateJustBefore`. -/
lemma stateJustBefore_colorSwap_div {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (t : ℝ) (x : ℤ × ℤ) :
    stateJustBefore (R.image Prod.swap) (B.image Prod.swap) (1 / r)
      (fun z ↦ (ω z.swap).swap) (fun z ↦ !coin z.swap) (t / r) x.swap =
      (stateJustBefore B R r ω coin t x).swap := by
  classical rw [stateJustBefore_def, stateJustBefore_def, eventTimes_div hr, List.filter_map]
  have hfn : ((fun τ ↦ @decide (τ < t / r) (Classical.propDecidable _)) ∘ (· / r)) =
      fun τ ↦ @decide (τ < t) (Classical.propDecidable _) := funext fun τ ↦ by
    simp only [Function.comp_apply, div_lt_div_iff_of_pos_right hr]
  rw [hfn, foldl_growthTick_colorSwap_div hr]; simp

lemma stateAt_eq_blue_iff_floor {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 ≤ t) {x : ℤ × ℤ} :
    stateAt B R r ω coin t x = .blue ↔ stateAt B R r ω coin (⌊t⌋₊ : ℝ) x = .blue := by
  have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  refine ⟨fun hb ↦ ?_, fun hb ↦ by rw [stateAt_mono_time hr hfl_le (by rw [hb]; decide), hb]⟩
  obtain ⟨tail, htail, heq⟩ := eventTimes_append_of_le hr hfl_le
  rw [stateAt_def, heq, List.foldl_append] at hb
  refine foldl_growthTick_eq_of_not_tick B R r coin .blue (Or.inl rfl) tail _ x (fun τ hτ ↦
    ⟨by rintro _ ⟨n, _, rfl⟩; have h1 : ⌊t⌋₊ < n := (by exact_mod_cast htail (n : ℝ) hτ)
        have h2 : n ≤ ⌊t⌋₊ :=
          Nat.le_floor (le_of_mem_eventTimes hr (heq ▸ List.mem_append_right _ hτ)); omega,
     fun h ↦ absurd h (by decide)⟩) hb

lemma stateAt_eq_red_iff_floor {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 ≤ t) {x : ℤ × ℤ} :
    stateAt B R r ω coin t x = .red ↔ stateAt B R r ω coin ((⌊t / r⌋₊ : ℝ) * r) x = .red := by
  have hfl := stateAt_eq_blue_iff_floor (B := R.image Prod.swap) (R := B.image Prod.swap)
    (one_div_pos.mpr hr) (ω := fun z ↦ (ω z.swap).swap) (coin := fun z ↦ !coin z.swap)
    (div_nonneg ht hr.le) (x := x.swap)
  have h1 := stateAt_colorSwap_div (B := B) (R := R) hr ω coin t x
  have h2 := stateAt_colorSwap_div (B := B) (R := R) hr ω coin ((⌊t / r⌋₊ : ℝ) * r) x
  rw [mul_div_cancel_right₀ _ hr.ne'] at h2; simp_all

lemma stateJustBefore_blue_iff_pred {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {n : ℕ} (hn : 1 ≤ n) {x : ℤ × ℤ} :
    stateJustBefore B R r ω coin (n : ℝ) x = .blue ↔
      stateAt B R r ω coin ((n - 1 : ℕ) : ℝ) x = .blue := by
  have hpred_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast Nat.sub_lt hn zero_lt_one
  obtain ⟨mid, hmid, hfilt⟩ := eventTimes_filter_lt_split hr hpred_lt
  refine ⟨fun hb ↦ ?_, fun hb ↦ by
    rw [stateJustBefore_eq_stateAt_of_ne_empty hr hpred_lt (by rw [hb]; decide), hb]⟩
  rw [stateJustBefore_def, hfilt, List.foldl_append] at hb
  refine foldl_growthTick_eq_of_not_tick B R r coin .blue (Or.inl rfl) mid _ x (fun τ hτ ↦
    ⟨by rintro _ ⟨m, _, rfl⟩; have hm1 : n - 1 < m := (by exact_mod_cast (hmid (m : ℝ) hτ).1)
        have hm2 : m < n := (by exact_mod_cast (hmid (m : ℝ) hτ).2); omega,
     fun h ↦ absurd h (by decide)⟩) hb

lemma stateJustBefore_red_iff_pred {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {k : ℕ} (hk : 1 ≤ k) {x : ℤ × ℤ} :
    stateJustBefore B R r ω coin ((k : ℝ) * r) x = .red ↔
      stateAt B R r ω coin (((k - 1 : ℕ) : ℝ) * r) x = .red := by
  have hpred_lt : ((k - 1 : ℕ) : ℝ) * r < (k : ℝ) * r :=
    (mul_lt_mul_iff_left₀ hr).mpr (by exact_mod_cast Nat.sub_lt hk zero_lt_one)
  obtain ⟨mid, hmid, hfilt⟩ := eventTimes_filter_lt_split hr hpred_lt
  refine ⟨fun hred ↦ ?_, fun hred ↦ by
    rw [stateJustBefore_eq_stateAt_of_ne_empty hr hpred_lt (by rw [hred]; decide), hred]⟩
  rw [stateJustBefore_def, hfilt, List.foldl_append] at hred
  refine foldl_growthTick_eq_of_not_tick B R r coin .red (Or.inr rfl) mid _ x (fun τ hτ ↦
    ⟨fun h ↦ absurd h (by decide), by
      rintro _ ⟨m, _, rfl⟩
      have hm1 : k - 1 < m :=
        by exact_mod_cast (mul_lt_mul_iff_left₀ hr).mp (hmid ((m : ℝ) * r) hτ).1
      have hm2 : m < k :=
        by exact_mod_cast (mul_lt_mul_iff_left₀ hr).mp (hmid ((m : ℝ) * r) hτ).2
      omega⟩) hred

lemma stateAt_ne_empty_of_blue_step {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hs : s < (n : ℝ)) (ht : (n : ℝ) ≤ t) {x b : ℤ × ℤ} (hb : b ∈ B)
    (hblue : stateAt B R r ω coin s (x + b) = .blue) : stateAt B R r ω coin t x ≠ .empty := by
  have hne_n : stateAt B R r ω coin (n : ℝ) x ≠ .empty := fun he ↦ by
    rw [stateAt_eq_growthTick_stateJustBefore B R hr, growthTick_eq_empty_iff] at he
    exact he.2.1 ⟨isBlueTick_nat hn, b, hb, by
      rw [stateJustBefore_eq_stateAt_of_ne_empty hr hs (by rw [hblue]; decide), hblue]⟩
  rwa [stateAt_mono_time hr ht hne_n]

lemma stateAt_ne_empty_of_red_step {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {k : ℕ} (hk : 1 ≤ k)
    {s t : ℝ} (hs : s < (k : ℝ) * r) (ht : (k : ℝ) * r ≤ t) {x y : ℤ × ℤ} (hy : y ∈ R)
    (hred : stateAt B R r ω coin s (x + y) = .red) : stateAt B R r ω coin t x ≠ .empty := by
  have hne := stateAt_ne_empty_of_blue_step (one_div_pos.mpr hr) hk (s := s / r) (t := t / r)
    (by rwa [div_lt_iff₀ hr]) (by rwa [le_div_iff₀ hr]) (Finset.mem_image_of_mem _ hy)
    (by rw [← Prod.swap_add, stateAt_colorSwap_div hr, hred, SiteColor.swap_red])
  rw [stateAt_colorSwap_div hr] at hne; simpa using hne

/-- If `stateJustBefore B R r ω coin t z = .blue` for `t > 0`, then `z` is already blue at some
integer tick `m < t`. -/
lemma blue_at_nat_lt_of_stateJustBefore_eq_blue {B R : Finset (ℤ × ℤ)} {r : ℝ}
    (hr : 0 < r) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 < t) {z : ℤ × ℤ}
    (hb : stateJustBefore B R r ω coin t z = .blue) :
    ∃ m : ℕ, (m : ℝ) < t ∧ stateAt B R r ω coin (m : ℝ) z = .blue := by
  classical
  let m : ℕ := if ∃ n : ℕ, (n : ℝ) = t then ⌊t⌋₊ - 1 else ⌊t⌋₊
  have hm_lt : (m : ℝ) < t := by
    by_cases h : ∃ n : ℕ, (n : ℝ) = t
    · rcases h with ⟨n, rfl⟩
      have hn : 1 ≤ n := Nat.cast_pos.mp ht
      simp only [m, exists_apply_eq_apply, ↓reduceIte, Nat.floor_natCast]
      exact_mod_cast Nat.sub_lt hn zero_lt_one
    · simp only [m, h, ↓reduceIte]
      exact lt_of_le_of_ne (Nat.floor_le ht.le) fun heq ↦ h ⟨⌊t⌋₊, heq⟩
  refine ⟨m, hm_lt, ?_⟩
  obtain ⟨mid, hmid, hfilt⟩ := eventTimes_filter_lt_split hr hm_lt
  rw [stateJustBefore_def, hfilt, List.foldl_append] at hb
  refine foldl_growthTick_eq_of_not_tick B R r coin .blue (Or.inl rfl) mid _ z (fun τ hτ ↦
    ⟨by
      rintro _ ⟨k, _, rfl⟩
      have hkm : m < k := (by exact_mod_cast (hmid (k : ℝ) hτ).1)
      by_cases h : ∃ n : ℕ, (n : ℝ) = t
      · rcases h with ⟨n, rfl⟩
        have hkn : k < n := (by exact_mod_cast (hmid (k : ℝ) hτ).2)
        simp only [m, exists_apply_eq_apply, ↓reduceIte, Nat.floor_natCast] at hkm; omega
      · have hkfl : k ≤ ⌊t⌋₊ := Nat.le_floor (hmid (k : ℝ) hτ).2.le
        simp only [m, h, ↓reduceIte] at hkm; omega,
     fun h ↦ absurd h (by decide)⟩) hb

/-- If `stateJustBefore B R r ω coin t z = .red` for `t > 0`, then `z` is already red at some
red tick `k * r < t`. -/
lemma red_at_nat_lt_of_stateJustBefore_eq_red {B R : Finset (ℤ × ℤ)} {r : ℝ}
    (hr : 0 < r) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 < t) {z : ℤ × ℤ}
    (hred : stateJustBefore B R r ω coin t z = .red) :
    ∃ k : ℕ, (k : ℝ) * r < t ∧ stateAt B R r ω coin ((k : ℝ) * r) z = .red := by
  have hb' : stateJustBefore (R.image Prod.swap) (B.image Prod.swap) (1 / r)
      (fun w ↦ (ω w.swap).swap) (fun w ↦ !coin w.swap) (t / r) z.swap = .blue := by
    rw [stateJustBefore_colorSwap_div hr, hred, SiteColor.swap_red]
  obtain ⟨k, hk_lt, hbk⟩ := blue_at_nat_lt_of_stateJustBefore_eq_blue
    (one_div_pos.mpr hr) (div_pos ht hr) hb'
  refine ⟨k, (lt_div_iff₀ hr).mp hk_lt, ?_⟩
  have hsw := stateAt_colorSwap_div (B := B) (R := R) hr ω coin ((k : ℝ) * r) z
  rw [mul_div_cancel_right₀ _ hr.ne', hbk] at hsw
  exact SiteColor.swap_eq_blue_iff.mp hsw.symm

end GrowthDynamics

section EventualStates

/-- Site `x` is eventually blue in the final configuration `ξ_∞`. -/
def eventuallyBlue (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool)
    (x : ℤ × ℤ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ stateAt B R r ω coin t x = .blue

/-- Site `x` is eventually red in the final configuration `ξ_∞`. -/
def eventuallyRed (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool)
    (x : ℤ × ℤ) : Prop := ∃ t : ℝ, 0 ≤ t ∧ stateAt B R r ω coin t x = .red

/-- Site `x` remains empty for all time `t ≥ 0`. -/
def foreverEmpty (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool)
    (x : ℤ × ℤ) : Prop := ∀ t : ℝ, 0 ≤ t → stateAt B R r ω coin t x = .empty

/-- Site `x` is eventually nonempty in the final configuration `ξ_∞`. -/
def eventuallyNonempty (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ stateAt B R r ω coin t x ≠ .empty

lemma eventuallyBlue_def (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyBlue B R r ω coin x ↔ ∃ t : ℝ, 0 ≤ t ∧ stateAt B R r ω coin t x = .blue := Iff.rfl
lemma eventuallyRed_def (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyRed B R r ω coin x ↔ ∃ t : ℝ, 0 ≤ t ∧ stateAt B R r ω coin t x = .red := Iff.rfl
lemma foreverEmpty_def (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    foreverEmpty B R r ω coin x ↔ ∀ t : ℝ, 0 ≤ t → stateAt B R r ω coin t x = .empty := Iff.rfl
lemma eventuallyNonempty_def (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyNonempty B R r ω coin x ↔
      ∃ t : ℝ, 0 ≤ t ∧ stateAt B R r ω coin t x ≠ .empty := Iff.rfl
lemma eventuallyBlue_of_init {B R : Finset (ℤ × ℤ)} {r : ℝ} {ω : ℤ × ℤ → SiteColor}
    {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} (h : ω x = .blue) :
    eventuallyBlue B R r ω coin x := ⟨0, le_rfl, by simp [h]⟩
lemma eventuallyRed_of_init {B R : Finset (ℤ × ℤ)} {r : ℝ} {ω : ℤ × ℤ → SiteColor}
    {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} (h : ω x = .red) :
    eventuallyRed B R r ω coin x := ⟨0, le_rfl, by simp [h]⟩

lemma not_eventuallyBlue_and_eventuallyRed {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    ¬ (eventuallyBlue B R r ω coin x ∧ eventuallyRed B R r ω coin x) := by
  rintro ⟨⟨t₁, _, hb⟩, ⟨t₂, _, hred⟩⟩
  have h1 := stateAt_mono_time hr (le_max_left t₁ t₂) (by rw [hb]; decide)
  have h2 := stateAt_mono_time hr (le_max_right t₁ t₂) (by rw [hred]; decide)
  rw [hb] at h1; rw [hred] at h2; rw [h1] at h2; exact absurd h2 (by decide)

lemma eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyNonempty B R r ω coin x ↔
      eventuallyBlue B R r ω coin x ∨ eventuallyRed B R r ω coin x := by
  refine ⟨fun ⟨t, ht, hne⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by simp [h]⟩)
    fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by simp [h]⟩⟩
  cases h : stateAt B R r ω coin t x <;> [exact Or.inl ⟨t, ht, h⟩; exact absurd h hne;
    exact Or.inr ⟨t, ht, h⟩]

lemma foreverEmpty_iff_not_eventuallyNonempty (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    foreverEmpty B R r ω coin x ↔ ¬ eventuallyNonempty B R r ω coin x := by
  simp [foreverEmpty_def, eventuallyNonempty_def]

lemma eventuallyBlue_or_eventuallyRed_or_foreverEmpty (B R : Finset (ℤ × ℤ)) (r : ℝ)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyBlue B R r ω coin x ∨ eventuallyRed B R r ω coin x ∨
      foreverEmpty B R r ω coin x := by
  by_cases h : eventuallyNonempty B R r ω coin x
  · exact ((eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed B R r ω coin x).mp h).imp_right
      Or.inl
  · exact Or.inr (Or.inr ((foreverEmpty_iff_not_eventuallyNonempty B R r ω coin x).mpr h))

lemma eventuallyBlue_iff_exists_nat {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    eventuallyBlue B R r ω coin x ↔ ∃ N : ℕ, stateAt B R r ω coin (N : ℝ) x = .blue :=
  ⟨fun ⟨t, ht, hb⟩ ↦ ⟨⌊t⌋₊, (stateAt_eq_blue_iff_floor hr ht).mp hb⟩,
   fun ⟨N, hN⟩ ↦ ⟨(N : ℝ), Nat.cast_nonneg N, hN⟩⟩

lemma eventuallyRed_iff_exists_nat {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    eventuallyRed B R r ω coin x ↔ ∃ K : ℕ, stateAt B R r ω coin ((K : ℝ) * r) x = .red :=
  ⟨fun ⟨t, ht, hred⟩ ↦ ⟨⌊t / r⌋₊, (stateAt_eq_red_iff_floor hr ht).mp hred⟩,
   fun ⟨K, hK⟩ ↦ ⟨(K : ℝ) * r, mul_nonneg (Nat.cast_nonneg K) hr.le, hK⟩⟩

lemma eventuallyNonempty_iff_exists_nat {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    eventuallyNonempty B R r ω coin x ↔ ∃ N : ℕ, stateAt B R r ω coin (N : ℝ) x ≠ .empty := by
  refine ⟨fun ⟨t, _, hne⟩ ↦ ⟨⌊t⌋₊ + 1, ?_⟩, fun ⟨N, hN⟩ ↦ ⟨(N : ℝ), Nat.cast_nonneg N, hN⟩⟩
  have hlt : t ≤ ((⌊t⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact (Nat.lt_floor_add_one t).le
  rw [stateAt_mono_time hr hlt hne]; exact hne

lemma foreverEmpty_iff_forall_nat {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    foreverEmpty B R r ω coin x ↔ ∀ N : ℕ, stateAt B R r ω coin (N : ℝ) x = .empty := by
  rw [foreverEmpty_iff_not_eventuallyNonempty, eventuallyNonempty_iff_exists_nat hr]; push Not; rfl

private lemma stateJustBefore_one_one (B R : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) : stateJustBefore B R 1 ω coin 1 = ω := by
  classical
  have he : (eventTimes 1 1).filter (fun τ ↦ decide (τ < 1)) = [] := by
    rw [List.filter_eq_nil_iff]; intro τ hτ; rw [mem_eventTimes_iff_le one_pos] at hτ
    have hlt : ¬ τ < 1 := by
      rcases hτ.2 with ⟨n, hn, rfl⟩ | ⟨k, hk, rfl⟩
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
    simp [hlt]
  rw [stateJustBefore_def, he, List.foldl_nil]

/-- Deterministic non-vacuity witness for `stateAt`: propagation of `.blue` at `t = 1` and
coin-mediated `.red` victory on a simultaneous tie at `t = 1`. -/
theorem exists_stateAt_propagation_and_tie_witness :
    ∃ (B R : Finset (ℤ × ℤ)) (ω₁ ω₂ : ℤ × ℤ → SiteColor) (coin₁ coin₂ : ℤ × ℤ → Bool),
      ω₁ (0, 0) = .empty ∧ stateAt B R 1 ω₁ coin₁ 1 (0, 0) = .blue ∧
      ω₂ (0, 0) = .empty ∧ stateAt B R 1 ω₂ coin₂ 1 (0, 0) = .red := by
  let B : Finset (ℤ × ℤ) := {unitE1}
  let R : Finset (ℤ × ℤ) := {unitE2}
  let ω₁ : ℤ × ℤ → SiteColor := fun z ↦ if z = (1, 0) then .blue else .empty
  let ω₂ : ℤ × ℤ → SiteColor :=
    fun z ↦ if z = (1, 0) then .blue else if z = (0, 1) then .red else .empty
  let coin₁ : ℤ × ℤ → Bool := fun _ ↦ false
  let coin₂ : ℤ × ℤ → Bool := fun _ ↦ true
  refine ⟨B, R, ω₁, ω₂, coin₁, coin₂, rfl, ?_, rfl, ?_⟩
  · rw [congrFun (stateAt_eq_growthTick_stateJustBefore B R one_pos ω₁ coin₁ 1) (0, 0),
      stateJustBefore_one_one, growthTick_eq_blue_iff]
    exact Or.inr ⟨rfl, by simpa using isBlueTick_nat le_rfl,
      ⟨unitE1, Finset.mem_singleton_self _, by simp [ω₁, unitE1_def]⟩, Or.inr rfl⟩
  · rw [congrFun (stateAt_eq_growthTick_stateJustBefore B R one_pos ω₂ coin₂ 1) (0, 0),
      stateJustBefore_one_one, growthTick_eq_red_iff]
    exact Or.inr ⟨rfl, ⟨1, le_rfl, by norm_num⟩,
      ⟨unitE2, Finset.mem_singleton_self _, by simp [ω₂, unitE2_def]⟩, Or.inr rfl⟩

/-- Deterministic non-vacuity witness showing simultaneous propagation of blue and red alongside
permanent blockage (`foreverEmpty`) on a site whose outgoing neighborhoods stay uncolored. -/
theorem exists_stateAt_foreverEmpty_nontrivial_witness :
    ∃ (B R : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool),
      eventuallyBlue B R 1 ω coin (-2, 0) ∧
      eventuallyRed B R 1 ω coin (0, -2) ∧
      foreverEmpty B R 1 ω coin (0, 0) := by
  let B : Finset (ℤ × ℤ) := {unitE1}; let R : Finset (ℤ × ℤ) := {unitE2}
  let ω : ℤ × ℤ → SiteColor :=
    fun z ↦ if z = (-1, 0) then .blue else if z = (0, -1) then .red else .empty
  let coin : ℤ × ℤ → Bool := fun _ ↦ false
  have hquad : ∀ (N : ℕ) (z : ℤ × ℤ), 0 ≤ z.1 → 0 ≤ z.2 →
      stateAt B R 1 ω coin (N : ℝ) z = .empty := by
    intro N; induction N with
    | zero =>
      intro z hz1 hz2; simp only [Nat.cast_zero, stateAt_zero, ω]
      split_ifs with h1 h2 <;> simp_all [Prod.ext_iff]
    | succ n ih =>
      intro z hz1 hz2
      have hjb_eq : ∀ w : ℤ × ℤ, 0 ≤ w.1 → 0 ≤ w.2 →
          stateJustBefore B R 1 ω coin ((n + 1 : ℕ) : ℝ) w = .empty := by
        intro w hw1 hw2; by_contra hne
        rcases (SiteColor.ne_empty_iff.mp hne) with hcb | hcr
        · have hb := (stateJustBefore_blue_iff_pred one_pos (Nat.succ_pos n)).mp hcb
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hb
          rw [ih w hw1 hw2] at hb; exact absurd hb (by decide)
        · have hr' := (stateJustBefore_red_iff_pred one_pos (Nat.succ_pos n)).mp
            (by simpa using hcr)
          simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, mul_one] at hr'
          rw [ih w hw1 hw2] at hr'; exact absurd hr' (by decide)
      rw [congrFun (stateAt_eq_growthTick_stateJustBefore B R one_pos ω coin ((n + 1 : ℕ) : ℝ)) z,
        growthTick_eq_empty_iff]
      refine ⟨hjb_eq z hz1 hz2, ?_, ?_⟩
      · rintro ⟨_, b, hbB, hbcol⟩; rw [Finset.mem_singleton] at hbB; subst hbB
        have h1 := hjb_eq (z + unitE1) (by simp [unitE1_def]; omega) (by simp [unitE1_def]; omega)
        rw [h1] at hbcol; exact absurd hbcol (by decide)
      · rintro ⟨_, y, hyR, hycol⟩; rw [Finset.mem_singleton] at hyR; subst hyR
        have h2 := hjb_eq (z + unitE2) (by simp [unitE2_def]; omega) (by simp [unitE2_def]; omega)
        rw [h2] at hycol; exact absurd hycol (by decide)
  refine ⟨B, R, ω, coin, ?_, ?_,
    (foreverEmpty_iff_forall_nat one_pos).mpr fun N ↦ hquad N _ le_rfl le_rfl⟩
  · refine (eventuallyBlue_iff_exists_nat one_pos).mpr ⟨1, ?_⟩
    rw [Nat.cast_one, congrFun (stateAt_eq_growthTick_stateJustBefore B R one_pos ω coin 1)
      (-2, 0), stateJustBefore_one_one, growthTick_eq_blue_iff]
    refine Or.inr ⟨by decide, by simpa using isBlueTick_nat le_rfl,
      ⟨unitE1, Finset.mem_singleton_self _, by simp [ω, unitE1_def]⟩, Or.inl ?_⟩
    rintro ⟨_, y, hyR, hycol⟩
    rw [Finset.mem_singleton] at hyR; subst hyR; simp [ω, unitE2_def] at hycol
  · refine (eventuallyRed_iff_exists_nat one_pos).mpr ⟨1, ?_⟩
    rw [Nat.cast_one, mul_one,
      congrFun (stateAt_eq_growthTick_stateJustBefore B R one_pos ω coin 1) (0, -2),
      stateJustBefore_one_one, growthTick_eq_red_iff]
    refine Or.inr ⟨by decide, ⟨1, le_rfl, by norm_num⟩,
      ⟨unitE2, Finset.mem_singleton_self _, by simp [ω, unitE2_def]⟩, Or.inl ?_⟩
    rintro ⟨_, b, hbB, hbcol⟩
    rw [Finset.mem_singleton] at hbB; subst hbB; simp [ω, unitE1_def] at hbcol

end EventualStates

end Papers.arxiv_2405_14723
