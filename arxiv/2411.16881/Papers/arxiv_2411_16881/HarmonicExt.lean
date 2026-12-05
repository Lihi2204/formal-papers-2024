module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Axinn, Calvin Osborne, Kasso A.
   Okoudjou, Olivia Rigatti, Helen Shi, "Orthogonal Polynomials on Bubble-Diamond Fractals",
   arXiv:2411.16881v1, https://arxiv.org/abs/2411.16881. Copyright (c) 2025 Elena Axinn, Calvin
   Osborne, Kasso A. Okoudjou, Olivia Rigatti, Helen Shi, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Papers.arxiv_2411_16881.GraphApprox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harmonic Extensions and Discrete Green's Functions

One-step and multi-step energy-minimizing harmonic extensions on finite bubble-diamond graphs
$G_\ell$, the energy-minimizing renormalization property (`prop:renormalizationprop`), harmonic
extension matrices (`eq:harmonicExtension`), piecewise harmonic tent functions $\psi_x^{(m)}$,
and the discrete Green's function $G_\ell(p, q)$ (`eq:greensfunctionfinite`).

## Main declarations
- `Papers.arxiv_2411_16881.harmonicExtMatrix`: Harmonic extension matrices $A_i$.
- `Papers.arxiv_2411_16881.cellHarmonicExt`: One-step energy-minimizing harmonic extension
  $V_\ell \to V_{\ell+1}$.
- `Papers.arxiv_2411_16881.harmonicExtLe`: Multi-step energy-minimizing harmonic extension
  $V_{\ell_1} \to V_{\ell_2}$ ($\ell_1 \le \ell_2$).
- `Papers.arxiv_2411_16881.graphEnergyLevel_le_of_extends`: Monotonicity of graph energy under
  arbitrary vertex extensions (`prop:renormalizationprop`).
- `Papers.arxiv_2411_16881.piecewiseHarmonic`: Piecewise harmonic tent function $\psi_x^{(m)}$
  on $V_\ell$ ($m \le \ell$).
- `Papers.arxiv_2411_16881.finiteGreen`: Discrete Green's function $G_\ell(p, q)$ on
  $V_\ell \times V_\ell$ (`eq:greensfunctionfinite`).

## Source correspondence
- `prop:renormalizationprop` (Section 2.1): `graphEnergyLevel_le_of_extends`,
  `graphEnergyLevel_harmonicExtLe`.
- `eq:greensfunctionfinite` (Section 2.1): `piecewiseHarmonic`, `finiteGreen`.
- `eq:harmonicExtension` (Section 3.1): `harmonicExtMatrix`.

## Formalization Notes
- None in this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2411_16881

/-- Harmonic extension matrices $A_i$ (`eq:harmonicExtension`) for $i \in \mathrm{Fin}(b + 2)$. -/
def harmonicExtMatrix (b : ℕ) (i : Fin (b + 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let r := renormConst b
  let s := ((b : ℝ) + 1) / (2 * (b : ℝ) + 1)
  if i.val = b then
    Matrix.of fun row col ↦
      match row, col with
      | 0, 0 => 1
      | 0, 1 => 0
      | 1, 0 => s
      | 1, 1 => r
  else if i.val = b + 1 then
    Matrix.of fun row col ↦
      match row, col with
      | 0, 0 => r
      | 0, 1 => s
      | 1, 0 => 0
      | 1, 1 => 1
  else
    Matrix.of fun row col ↦
      match row, col with
      | 0, 0 => s
      | 0, 1 => r
      | 1, 0 => r
      | 1, 1 => s

theorem harmonicExtMatrix_def (b : ℕ) (i : Fin (b + 2)) :
    harmonicExtMatrix b i =
      let r := renormConst b
      let s := ((b : ℝ) + 1) / (2 * (b : ℝ) + 1)
      if i.val = b then
        Matrix.of fun row col ↦
          match row, col with
          | 0, 0 => 1
          | 0, 1 => 0
          | 1, 0 => s
          | 1, 1 => r
      else if i.val = b + 1 then
        Matrix.of fun row col ↦
          match row, col with
          | 0, 0 => r
          | 0, 1 => s
          | 1, 0 => 0
          | 1, 1 => 1
      else
        Matrix.of fun row col ↦
          match row, col with
          | 0, 0 => s
          | 0, 1 => r
          | 1, 0 => r
          | 1, 1 => s :=
  rfl

/-- Left endpoint weight of cell $i \in \mathrm{Fin}(b + 2)$ under harmonic subdivision. -/
def cellLeftWeight (b : ℕ) (i : Fin (b + 2)) : ℝ × ℝ :=
  if i.val = b then (1, 0)
  else if i.val = b + 1 then (renormConst b, ((b : ℝ) + 1) / (2 * (b : ℝ) + 1))
  else (((b : ℝ) + 1) / (2 * (b : ℝ) + 1), renormConst b)

theorem cellLeftWeight_def (b : ℕ) (i : Fin (b + 2)) :
    cellLeftWeight b i =
      if i.val = b then (1, 0)
      else if i.val = b + 1 then (renormConst b, ((b : ℝ) + 1) / (2 * (b : ℝ) + 1))
      else (((b : ℝ) + 1) / (2 * (b : ℝ) + 1), renormConst b) :=
  rfl

/-- Right endpoint weight of cell $i \in \mathrm{Fin}(b + 2)$ under harmonic subdivision. -/
def cellRightWeight (b : ℕ) (i : Fin (b + 2)) : ℝ × ℝ :=
  if i.val = b then (((b : ℝ) + 1) / (2 * (b : ℝ) + 1), renormConst b)
  else if i.val = b + 1 then (0, 1)
  else (renormConst b, ((b : ℝ) + 1) / (2 * (b : ℝ) + 1))

theorem cellRightWeight_def (b : ℕ) (i : Fin (b + 2)) :
    cellRightWeight b i =
      if i.val = b then (((b : ℝ) + 1) / (2 * (b : ℝ) + 1), renormConst b)
      else if i.val = b + 1 then (0, 1)
      else (renormConst b, ((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) :=
  rfl

/-- Base-level (`ℓ = 0 → 1`) harmonic extension operator. -/
def harmonicExtBase (b : ℕ) (f : BDVertex b 0 → ℝ) : BDVertex b 1 → ℝ :=
  Quotient.lift
    (fun p : Fin (b + 2) × BDVertex b 0 ↦
      let w := if p.2 = q1Vertex b 0 then cellLeftWeight b p.1 else cellRightWeight b p.1
      w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0))
    (by
      intro x y h
      have hvalL : ∀ z : Fin (b + 2) × BDVertex b 0,
          IsLeftInnerGlue b (q1Vertex b 0) (q2Vertex b 0) z →
          (let w := if z.2 = q1Vertex b 0 then cellLeftWeight b z.1 else cellRightWeight b z.1
           w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0)) =
            (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * f (q1Vertex b 0) +
              renormConst b * f (q2Vertex b 0) := by
        intro z hz
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hne : q2Vertex b 0 ≠ q1Vertex b 0 := (q1Vertex_ne_q2Vertex b 0).symm
          simp [h1, h2, hne, cellRightWeight]
        · have hne1 : z.1.val ≠ b := by omega
          have hne2 : z.1.val ≠ b + 1 := by omega
          simp [h2, hne1, hne2, cellLeftWeight]
      have hvalR : ∀ z : Fin (b + 2) × BDVertex b 0,
          IsRightInnerGlue b (q1Vertex b 0) (q2Vertex b 0) z →
          (let w := if z.2 = q1Vertex b 0 then cellLeftWeight b z.1 else cellRightWeight b z.1
           w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0)) =
            renormConst b * f (q1Vertex b 0) +
              (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * f (q2Vertex b 0) := by
        intro z hz
        rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hne1 : z.1.val ≠ b := by omega
          have hne2 : z.1.val ≠ b + 1 := by omega
          have hne : q2Vertex b 0 ≠ q1Vertex b 0 := (q1Vertex_ne_q2Vertex b 0).symm
          simp [h2, hne1, hne2, hne, cellRightWeight]
        · simp [h1, h2, cellLeftWeight]
      rcases h with rfl | ⟨hxL, hyL⟩ | ⟨hxR, hyR⟩
      · rfl
      · rw [hvalL x hxL, hvalL y hyL]
      · rw [hvalR x hxR, hvalR y hyR])

theorem harmonicExtBase_embedStep (b : ℕ) (f : BDVertex b 0 → ℝ) (v : BDVertex b 0) :
    harmonicExtBase b f (embedStep b 0 v) = f v := by
  change Fin 2 at v
  fin_cases v
  · change harmonicExtBase b f (embedStep b 0 (q1Vertex b 0)) = f (q1Vertex b 0)
    rw [embedStep_q1Vertex b 0]
    change (let w := if q1Vertex b 0 = q1Vertex b 0 then cellLeftWeight b ⟨b, by omega⟩
            else cellRightWeight b ⟨b, by omega⟩
            w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0)) = f (q1Vertex b 0)
    simp [cellLeftWeight]
  · change harmonicExtBase b f (embedStep b 0 (q2Vertex b 0)) = f (q2Vertex b 0)
    rw [embedStep_q2Vertex b 0]
    have hne : q2Vertex b 0 ≠ q1Vertex b 0 := (q1Vertex_ne_q2Vertex b 0).symm
    change (let w := if q2Vertex b 0 = q1Vertex b 0 then cellLeftWeight b ⟨b + 1, by omega⟩
            else cellRightWeight b ⟨b + 1, by omega⟩
            w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0)) = f (q2Vertex b 0)
    simp [hne, cellRightWeight]

/-- Bundled one-step harmonic extension operator together with its restriction property. -/
structure CellHarmonicExtData (b ℓ : ℕ) where
  /-- Extension map `(V_ℓ → ℝ) → (V_{ℓ+1} → ℝ)`. -/
  ext : (BDVertex b ℓ → ℝ) → (BDVertex b (ℓ + 1) → ℝ)
  /-- Restriction to `V_ℓ` recovers the original function. -/
  restrict : ∀ (f : BDVertex b ℓ → ℝ) (v : BDVertex b ℓ), ext f (embedStep b ℓ v) = f v

/-- Inductive construction of `CellHarmonicExtData b ℓ`. -/
def cellHarmonicExtData (b : ℕ) : (ℓ : ℕ) → CellHarmonicExtData b ℓ
  | 0 =>
      { ext := harmonicExtBase b
        restrict := harmonicExtBase_embedStep b }
  | k + 1 =>
      let prev := cellHarmonicExtData b k
      { ext := fun f v ↦
          Quotient.liftOn v
            (fun p : Fin (b + 2) × BDVertex b (k + 1) ↦
              prev.ext (f ∘ cellMap b k p.1) p.2)
            (by
              intro x y h
              have hvalL : ∀ z : Fin (b + 2) × BDVertex b (k + 1),
                  IsLeftInnerGlue b (q1Vertex b (k + 1)) (q2Vertex b (k + 1)) z →
                  prev.ext (f ∘ cellMap b k z.1) z.2 = f (innerLeftVertex b k) := by
                intro z hz
                rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h2, ← embedStep_q2Vertex b k, prev.restrict]
                  simp only [Function.comp_apply]
                  have hi : z.1 = ⟨b, by omega⟩ := Fin.ext h1
                  rw [hi]
                  rfl
                · rw [h2, ← embedStep_q1Vertex b k, prev.restrict]
                  simp only [Function.comp_apply]
                  rw [cellMap_middle_q1 b k z.1 h1]
              have hvalR : ∀ z : Fin (b + 2) × BDVertex b (k + 1),
                  IsRightInnerGlue b (q1Vertex b (k + 1)) (q2Vertex b (k + 1)) z →
                  prev.ext (f ∘ cellMap b k z.1) z.2 = f (innerRightVertex b k) := by
                intro z hz
                rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · rw [h2, ← embedStep_q2Vertex b k, prev.restrict]
                  simp only [Function.comp_apply]
                  rw [cellMap_middle_q2 b k z.1 h1]
                · rw [h2, ← embedStep_q1Vertex b k, prev.restrict]
                  simp only [Function.comp_apply]
                  have hi : z.1 = ⟨b + 1, by omega⟩ := Fin.ext h1
                  rw [hi]
                  rfl
              rcases h with rfl | ⟨hxL, hyL⟩ | ⟨hxR, hyR⟩
              · rfl
              · rw [hvalL x hxL, hvalL y hyL]
              · rw [hvalR x hxR, hvalR y hyR])
        restrict := by
          intro f v
          refine Quotient.inductionOn v fun p ↦ ?_
          change prev.ext (f ∘ cellMap b k p.1) (embedStep b k p.2) =
            f (cellMap b k p.1 p.2)
          rw [prev.restrict]
          rfl }

/-- One-step energy-minimizing harmonic extension $V_\ell \to V_{\ell+1}$. -/
def cellHarmonicExt (b ℓ : ℕ) (f : BDVertex b ℓ → ℝ) : BDVertex b (ℓ + 1) → ℝ :=
  (cellHarmonicExtData b ℓ).ext f

@[simp]
theorem cellHarmonicExt_embedStep (b ℓ : ℕ) (f : BDVertex b ℓ → ℝ) (v : BDVertex b ℓ) :
    cellHarmonicExt b ℓ f (embedStep b ℓ v) = f v :=
  (cellHarmonicExtData b ℓ).restrict f v

@[simp]
theorem cellHarmonicExt_cellMap (b ℓ : ℕ) (f : BDVertex b (ℓ + 1) → ℝ)
    (i : Fin (b + 2)) (v : BDVertex b (ℓ + 1)) :
    cellHarmonicExt b (ℓ + 1) f (cellMap b (ℓ + 1) i v) =
      cellHarmonicExt b ℓ (f ∘ cellMap b ℓ i) v :=
  rfl

theorem cellHarmonicExt_zero_q1 (b : ℕ) (f : BDVertex b 0 → ℝ) :
    cellHarmonicExt b 0 f (q1Vertex b 1) = f (q1Vertex b 0) := by
  rw [← embedStep_q1Vertex b 0, cellHarmonicExt_embedStep]

theorem cellHarmonicExt_zero_q2 (b : ℕ) (f : BDVertex b 0 → ℝ) :
    cellHarmonicExt b 0 f (q2Vertex b 1) = f (q2Vertex b 0) := by
  rw [← embedStep_q2Vertex b 0, cellHarmonicExt_embedStep]

theorem cellHarmonicExt_zero_innerLeft (b : ℕ) (f : BDVertex b 0 → ℝ) :
    cellHarmonicExt b 0 f (innerLeftVertex b 0) =
      (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * f (q1Vertex b 0) +
        renormConst b * f (q2Vertex b 0) := by
  have hne : q2Vertex b 0 ≠ q1Vertex b 0 := (q1Vertex_ne_q2Vertex b 0).symm
  change (let w := if q2Vertex b 0 = q1Vertex b 0 then cellLeftWeight b ⟨b, by omega⟩
          else cellRightWeight b ⟨b, by omega⟩
          w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0)) = _
  simp only [hne, ↓reduceIte, cellRightWeight]

theorem cellHarmonicExt_zero_innerRight (b : ℕ) (f : BDVertex b 0 → ℝ) :
    cellHarmonicExt b 0 f (innerRightVertex b 0) =
      renormConst b * f (q1Vertex b 0) +
        (((b : ℝ) + 1) / (2 * (b : ℝ) + 1)) * f (q2Vertex b 0) := by
  have hne : ¬ (b + 1 = b) := by omega
  change (let w := if q1Vertex b 0 = q1Vertex b 0 then cellLeftWeight b ⟨b + 1, by omega⟩
          else cellRightWeight b ⟨b + 1, by omega⟩
          w.1 * f (q1Vertex b 0) + w.2 * f (q2Vertex b 0)) = _
  simp only [↓reduceIte, cellLeftWeight, hne]

theorem graphEnergyLevel_one (b : ℕ) (g : BDVertex b 1 → ℝ) :
    graphEnergyLevel b 1 g =
      (renormConst b)⁻¹ *
        ((g (q1Vertex b 1) - g (innerLeftVertex b 0)) ^ 2 +
          (g (q2Vertex b 1) - g (innerRightVertex b 0)) ^ 2 +
          (b : ℝ) * (g (innerLeftVertex b 0) - g (innerRightVertex b 0)) ^ 2) := by
  rw [graphEnergyLevel_def]
  have hpow : (renormConst b) ^ (-((1 : ℕ) : ℤ)) = (renormConst b)⁻¹ := by
    simp
  rw [hpow]
  congr 1
  change ∑ p : Fin (b + 2) × Unit,
      (g (cellMap b 0 p.1 (q1Vertex b 0)) - g (cellMap b 0 p.1 (q2Vertex b 0))) ^ 2 = _
  rw [Fintype.sum_prod_type]
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton]
  have hsplit :
      ∑ i : Fin (b + 2),
        (g (cellMap b 0 i (q1Vertex b 0)) - g (cellMap b 0 i (q2Vertex b 0))) ^ 2 =
      (g (cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0)) -
          g (cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0))) ^ 2 +
        (g (cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0)) -
          g (cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0))) ^ 2 +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
          (g (cellMap b 0 i (q1Vertex b 0)) - g (cellMap b 0 i (q2Vertex b 0))) ^ 2 := by
    have hdisj : Disjoint ({⟨b, by omega⟩, ⟨b + 1, by omega⟩} : Finset (Fin (b + 2)))
        (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx2
      rcases hx1 with rfl | rfl
      · change b < b at hx2; omega
      · change b + 1 < b at hx2; omega
    have hunion : ({⟨b, by omega⟩, ⟨b + 1, by omega⟩} : Finset (Fin (b + 2))) ∪
        Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases hlt : x.val < b
      · exact Or.inr hlt
      · left
        have hx : x.val < b + 2 := x.2
        have hcases : x.val = b ∨ x.val = b + 1 := by omega
        rcases hcases with h1 | h2
        · exact Or.inl (Fin.ext h1)
        · exact Or.inr (Fin.ext h2)
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj,
      Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
  rw [hsplit]
  have hmid :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
        (g (cellMap b 0 i (q1Vertex b 0)) - g (cellMap b 0 i (q2Vertex b 0))) ^ 2 =
      (b : ℝ) * (g (innerLeftVertex b 0) - g (innerRightVertex b 0)) ^ 2 := by
    have hcongr :
        ∑ i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
          (g (cellMap b 0 i (q1Vertex b 0)) - g (cellMap b 0 i (q2Vertex b 0))) ^ 2 =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b),
          (g (innerLeftVertex b 0) - g (innerRightVertex b 0)) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [cellMap_middle_q1 b 0 i hi, cellMap_middle_q2 b 0 i hi]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard : (Finset.univ.filter (fun i : Fin (b + 2) ↦ i.val < b)).card =
        (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij (fun i hi ↦ (⟨i.val, (Finset.mem_filter.mp hi).2⟩ : Fin b)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i₁ _ i₂ _ h; ext; exact Fin.mk.inj h
      · intro j _
        have hj : j.val < b + 2 := Nat.lt_trans j.2 (by omega)
        refine ⟨⟨j.val, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    rw [hcard, Finset.card_fin]
  have hq1 : cellMap b 0 ⟨b, by omega⟩ (q1Vertex b 0) = q1Vertex b 1 := cellMap_left_q1 b 0
  have hq2 : cellMap b 0 ⟨b + 1, by omega⟩ (q2Vertex b 0) = q2Vertex b 1 := cellMap_right_q2 b 0
  have hp1 : cellMap b 0 ⟨b, by omega⟩ (q2Vertex b 0) = innerLeftVertex b 0 := rfl
  have hp2 : cellMap b 0 ⟨b + 1, by omega⟩ (q1Vertex b 0) = innerRightVertex b 0 := rfl
  rw [hmid, hq1, hq2, hp1, hp2]
  ring

theorem graphEnergyLevel_cellHarmonicExt {b : ℕ} (hb : 1 ≤ b) :
    (ℓ : ℕ) → ∀ (f : BDVertex b ℓ → ℝ),
      graphEnergyLevel b (ℓ + 1) (cellHarmonicExt b ℓ f) = graphEnergyLevel b ℓ f
  | 0, f => by
      rw [graphEnergyLevel_one, graphEnergyLevel_zero, cellHarmonicExt_zero_q1,
        cellHarmonicExt_zero_q2, cellHarmonicExt_zero_innerLeft, cellHarmonicExt_zero_innerRight,
        renormConst_def]
      have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2b1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by positivity
      field_simp [hb0.ne', h2b1.ne']
      ring
  | k + 1, f => by
      rw [graphEnergyLevel_succ hb (k + 1), graphEnergyLevel_succ hb k]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact graphEnergyLevel_cellHarmonicExt hb k (f ∘ cellMap b k i)

theorem graphEnergyLevel_zero_le_one {b : ℕ} (hb : 1 ≤ b) (f : BDVertex b 0 → ℝ)
    (g : BDVertex b 1 → ℝ) (hext : ∀ v, g (embedStep b 0 v) = f v) :
    graphEnergyLevel b 0 f ≤ graphEnergyLevel b 1 g := by
  rw [graphEnergyLevel_zero, graphEnergyLevel_one]
  have hq1 : g (q1Vertex b 1) = f (q1Vertex b 0) := by
    rw [← embedStep_q1Vertex]
    exact hext (q1Vertex b 0)
  have hq2 : g (q2Vertex b 1) = f (q2Vertex b 0) := by
    rw [← embedStep_q2Vertex]
    exact hext (q2Vertex b 0)
  rw [hq1, hq2, renormConst_def]
  have hb0 : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2b1 : (0 : ℝ) < 2 * (b : ℝ) + 1 := by positivity
  rw [inv_div, div_mul_eq_mul_div, le_div_iff₀ hb0]
  set x0 := f (q1Vertex b 0)
  set x3 := f (q2Vertex b 0)
  set x1 := g (innerLeftVertex b 0)
  set x2 := g (innerRightVertex b 0)
  set u1 := x1 - (((b : ℝ) + 1) * x0 + (b : ℝ) * x3) / (2 * (b : ℝ) + 1)
  set u2 := x2 - ((b : ℝ) * x0 + ((b : ℝ) + 1) * x3) / (2 * (b : ℝ) + 1)
  have hid : (2 * (b : ℝ) + 1) * ((x0 - x1) ^ 2 + (x3 - x2) ^ 2 + (b : ℝ) * (x1 - x2) ^ 2) -
      (x0 - x3) ^ 2 * (b : ℝ) =
      (2 * (b : ℝ) + 1) * (u1 ^ 2 + u2 ^ 2 + (b : ℝ) * (u1 - u2) ^ 2) := by
    dsimp only [u1, u2]
    field_simp [h2b1.ne']
    ring
  have hnonneg : 0 ≤ (2 * (b : ℝ) + 1) * (u1 ^ 2 + u2 ^ 2 + (b : ℝ) * (u1 - u2) ^ 2) := by
    positivity
  linarith

theorem graphEnergyLevel_le_succ {b : ℕ} (hb : 1 ≤ b) :
    (ℓ : ℕ) → ∀ (f : BDVertex b ℓ → ℝ) (g : BDVertex b (ℓ + 1) → ℝ),
      (∀ v, g (embedStep b ℓ v) = f v) → graphEnergyLevel b ℓ f ≤ graphEnergyLevel b (ℓ + 1) g
  | 0, f, g, hext => graphEnergyLevel_zero_le_one hb f g hext
  | k + 1, f, g, hext => by
      rw [graphEnergyLevel_succ hb k f, graphEnergyLevel_succ hb (k + 1) g]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (renormConst_pos hb).le)
      refine Finset.sum_le_sum fun i _ ↦ ?_
      refine graphEnergyLevel_le_succ hb k (f ∘ cellMap b k i) (g ∘ cellMap b (k + 1) i) fun v ↦ ?_
      simp only [Function.comp_apply]
      rw [← embedStep_cellMap]
      exact hext (cellMap b k i v)

/-- Multi-step energy-minimizing harmonic extension $V_{\ell_1} \to V_{\ell_2}$ for
$\ell_1 \le \ell_2$. -/
def harmonicExtLe (b ℓ₁ : ℕ) : (ℓ₂ : ℕ) → ℓ₁ ≤ ℓ₂ → (BDVertex b ℓ₁ → ℝ) → (BDVertex b ℓ₂ → ℝ)
  | 0, h, f => (Nat.le_zero.mp h) ▸ f
  | k + 1, h, f =>
      if hlt : ℓ₁ ≤ k then
        cellHarmonicExt b k (harmonicExtLe b ℓ₁ k hlt f)
      else
        (by omega : ℓ₁ = k + 1) ▸ f

@[simp]
theorem harmonicExtLe_refl (b ℓ : ℕ) (h : ℓ ≤ ℓ) (f : BDVertex b ℓ → ℝ) :
    harmonicExtLe b ℓ ℓ h f = f := by
  cases ℓ with
  | zero => rfl
  | succ k =>
      simp only [harmonicExtLe, Nat.not_le_of_gt (Nat.lt_succ_self k), ↓reduceDIte]

theorem harmonicExtLe_succ_right (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) (h' : ℓ₁ ≤ ℓ₂ + 1)
    (f : BDVertex b ℓ₁ → ℝ) :
    harmonicExtLe b ℓ₁ (ℓ₂ + 1) h' f = cellHarmonicExt b ℓ₂ (harmonicExtLe b ℓ₁ ℓ₂ h f) := by
  simp only [harmonicExtLe]
  split_ifs
  rfl

theorem harmonicExtLe_embedLe (b ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂) (f : BDVertex b ℓ₁ → ℝ)
    (v : BDVertex b ℓ₁) :
    harmonicExtLe b ℓ₁ ℓ₂ h f (embedLe b ℓ₁ ℓ₂ h v) = f v := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      simp
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · rw [harmonicExtLe_succ_right b ℓ₁ k hk h, embedLe_succ_right b ℓ₁ k hk h,
          cellHarmonicExt_embedStep, ih hk]
      · obtain rfl : ℓ₁ = k + 1 := by omega
        simp

theorem graphEnergyLevel_harmonicExtLe {b : ℕ} (hb : 1 ≤ b) (ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂)
    (f : BDVertex b ℓ₁ → ℝ) :
    graphEnergyLevel b ℓ₂ (harmonicExtLe b ℓ₁ ℓ₂ h f) = graphEnergyLevel b ℓ₁ f := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      simp
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · rw [harmonicExtLe_succ_right b ℓ₁ k hk h, graphEnergyLevel_cellHarmonicExt hb k, ih hk]
      · obtain rfl : ℓ₁ = k + 1 := by omega
        simp

/-- Monotonicity of finite graph energy under arbitrary extensions (`prop:renormalizationprop`):
if $\ell_1 \le \ell_2$ and $g|_{V_{\ell_1}} = f$, then $\mathcal{E}_{\ell_1}(f) \le
\mathcal{E}_{\ell_2}(g)$. -/
theorem graphEnergyLevel_le_of_extends {b : ℕ} (hb : 1 ≤ b) (ℓ₁ ℓ₂ : ℕ) (h : ℓ₁ ≤ ℓ₂)
    (f : BDVertex b ℓ₁ → ℝ) (g : BDVertex b ℓ₂ → ℝ)
    (hext : ∀ v, g (embedLe b ℓ₁ ℓ₂ h v) = f v) :
    graphEnergyLevel b ℓ₁ f ≤ graphEnergyLevel b ℓ₂ g := by
  induction ℓ₂ with
  | zero =>
      obtain rfl : ℓ₁ = 0 := Nat.le_zero.mp h
      have hfg : g = f := funext fun v ↦ by simpa using hext v
      rw [hfg]
  | succ k ih =>
      by_cases hk : ℓ₁ ≤ k
      · refine le_trans
          (ih hk (fun w : BDVertex b k ↦ g (embedStep b k w)) fun v ↦ ?_)
          (graphEnergyLevel_le_succ hb k _ g fun _ ↦ rfl)
        rw [← embedLe_succ_right b ℓ₁ k hk h]
        exact hext v
      · obtain rfl : ℓ₁ = k + 1 := by omega
        have hfg : g = f := funext fun v ↦ by simpa using hext v
        rw [hfg]

/-- Piecewise harmonic tent basis function $\psi_x^{(m)}$ on $V_\ell$ (`m ≤ ℓ`), equal to `1`
at `x ∈ V_m` and `0` on `V_m \ {x}`, extended harmonically to `V_ℓ`. -/
def piecewiseHarmonic (b m ℓ : ℕ) (h : m ≤ ℓ) (x : BDVertex b m) : BDVertex b ℓ → ℝ :=
  harmonicExtLe b m ℓ h (fun y ↦ if y = x then 1 else 0)

theorem piecewiseHarmonic_embedLe (b m ℓ : ℕ) (h : m ≤ ℓ) (x y : BDVertex b m) :
    piecewiseHarmonic b m ℓ h x (embedLe b m ℓ h y) = if y = x then 1 else 0 :=
  harmonicExtLe_embedLe b m ℓ h (fun z ↦ if z = x then 1 else 0) y

/-- Pointwise coupling weight $g_m(x, y)$ in the discrete Green's function
(`eq:greensfunctionfinite`). -/
def greenKernelWeight (b m : ℕ) (x y : BDVertex b (m + 1)) : ℝ :=
  (renormConst b) ^ (m + 2) * (if x = y then ((b : ℝ) + 1) / (b : ℝ) else 1)

theorem greenKernelWeight_symm (b m : ℕ) (x y : BDVertex b (m + 1)) :
    greenKernelWeight b m x y = greenKernelWeight b m y x := by
  unfold greenKernelWeight
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := Ne.symm h
    simp [h, h']

/-- Discrete Green's function $G_\ell(p, q)$ on $V_\ell \times V_\ell$
(`eq:greensfunctionfinite`). -/
def finiteGreen (b ℓ : ℕ) (p q : BDVertex b ℓ) : ℝ :=
  ∑ m ∈ (Finset.range (ℓ + 1)).attach,
    let hm : m.1 + 1 ≤ ℓ + 1 :=
      Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)) 1
    ∑ x ∈ Finset.univ.filter (fun z : BDVertex b (m.1 + 1) ↦
        ∀ u : BDVertex b m.1, embedStep b m.1 u ≠ z),
      ∑ y ∈ Finset.univ.filter (fun z : BDVertex b (m.1 + 1) ↦
          ∀ u : BDVertex b m.1, embedStep b m.1 u ≠ z),
        greenKernelWeight b m.1 x y *
          piecewiseHarmonic b (m.1 + 1) (ℓ + 1) hm x (embedStep b ℓ p) *
          piecewiseHarmonic b (m.1 + 1) (ℓ + 1) hm y (embedStep b ℓ q)

theorem finiteGreen_symm (b ℓ : ℕ) (p q : BDVertex b ℓ) :
    finiteGreen b ℓ p q = finiteGreen b ℓ q p := by
  unfold finiteGreen
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  rw [greenKernelWeight_symm]
  ring

theorem finiteGreen_q1_left (b ℓ : ℕ) (q : BDVertex b ℓ) :
    finiteGreen b ℓ (q1Vertex b ℓ) q = 0 := by
  unfold finiteGreen
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hm : m.1 + 1 ≤ ℓ + 1 :=
    Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)) 1
  have hxq1 : q1Vertex b (m.1 + 1) ≠ x := by
    rw [← embedStep_q1Vertex b m.1]
    exact hx (q1Vertex b m.1)
  have hp : piecewiseHarmonic b (m.1 + 1) (ℓ + 1) hm x (embedStep b ℓ (q1Vertex b ℓ)) = 0 := by
    rw [embedStep_q1Vertex b ℓ, ← embedLe_q1Vertex b (m.1 + 1) (ℓ + 1) hm,
      piecewiseHarmonic_embedLe]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hxq1 h)
  rw [hp, mul_zero, zero_mul]

theorem finiteGreen_q2_left (b ℓ : ℕ) (q : BDVertex b ℓ) :
    finiteGreen b ℓ (q2Vertex b ℓ) q = 0 := by
  unfold finiteGreen
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y _ ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hm : m.1 + 1 ≤ ℓ + 1 :=
    Nat.add_le_add_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)) 1
  have hxq2 : q2Vertex b (m.1 + 1) ≠ x := by
    rw [← embedStep_q2Vertex b m.1]
    exact hx (q2Vertex b m.1)
  have hp : piecewiseHarmonic b (m.1 + 1) (ℓ + 1) hm x (embedStep b ℓ (q2Vertex b ℓ)) = 0 := by
    rw [embedStep_q2Vertex b ℓ, ← embedLe_q2Vertex b (m.1 + 1) (ℓ + 1) hm,
      piecewiseHarmonic_embedLe]
    exact ite_eq_right_iff.mpr fun h ↦ False.elim (hxq2 h)
  rw [hp, mul_zero, zero_mul]

end Papers.arxiv_2411_16881
