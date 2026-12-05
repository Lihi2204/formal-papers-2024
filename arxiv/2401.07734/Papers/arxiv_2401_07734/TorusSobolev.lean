module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Regularity
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Periodic Torus Sobolev Space, Classical Derivative Equivalence, and Real Subspace

Core Hilbert space `TorusSobolev n m` (weighted `ℓ²(ℤⁿ, ℂ)`), its bi-Lipschitz equivalence to
`PeriodicBox.PeriodicBoxSobolev`, the Fourier transform `fourierTransform`, embedding `toL2`,
compact diagonal operator `diagWeightOp`, classical `C^m` periodic derivative-norm bounds
(Proposition 1), and real-valued subspaces `TorusSobolevReal` and `LpReal` from Sections 2–3 of
Henrion–Rudi, arXiv:2401.07734v3 (`sobolevmoments-arxiv3.tex`).

## Main declarations

* `Papers.arxiv_2401_07734.algebraicDegree`, `Papers.arxiv_2401_07734.harmonicDegree`:
  degrees on `c₀(ℤⁿ)`.
* `Papers.arxiv_2401_07734.sobolevWeight`,
  `Papers.arxiv_2401_07734.sobolevWeight_tendsto_atTop`: Fourier weights.
* `Papers.arxiv_2401_07734.TorusSobolev`, `Papers.arxiv_2401_07734.toℓ2ₗᵢ`,
  `Papers.arxiv_2401_07734.coeffCLM`, `Papers.arxiv_2401_07734.single`,
  `Papers.arxiv_2401_07734.hasSum_single`, `Papers.arxiv_2401_07734.conj`.
* `Papers.arxiv_2401_07734.toPeriodicBoxSobolevEquiv`,
  `Papers.arxiv_2401_07734.fourierTransform`, `Papers.arxiv_2401_07734.toL2`,
  `Papers.arxiv_2401_07734.diagWeightOp`,
  `Papers.arxiv_2401_07734.isCompactOperator_diagWeightOp`.
* `Papers.arxiv_2401_07734.ofContDiffPeriodic`, `Papers.arxiv_2401_07734.derivativeNormSq`,
  `Papers.arxiv_2401_07734.norm_sq_ofContDiffPeriodic_le`,
  `Papers.arxiv_2401_07734.le_norm_sq_ofContDiffPeriodic`:
  Proposition 1 (classical derivative-norm equivalence).
* `Papers.arxiv_2401_07734.TorusSobolevReal`, `Papers.arxiv_2401_07734.LpReal`,
  `Papers.arxiv_2401_07734.fourierTransformReal`,
  `Papers.arxiv_2401_07734.diagWeightOpReal`.

## Source correspondence

* Multi-indices and degrees: `algebraicDegree`, `harmonicDegree`.
* Sobolev Fourier weights and Proposition 1 (`\label{sec:fourier}`, line 147): `sobolevWeight`,
  `norm_sq_eq_tsum_weighted`, `toPeriodicBoxSobolevEquiv`, `norm_sq_ofContDiffPeriodic_le`,
  `le_norm_sq_ofContDiffPeriodic`.
* Fourier transform `F` and compact operator `W` (lines 140–152): `fourierTransform`, `toL2`,
  `mFourierCoeff_toL2`, `diagWeightOp`, `isCompactOperator_diagWeightOp`.

## Formalization Notes

* Proposition 1 (line 147) writes `\|f\|^2_{H^m(T^n)} = \sum_{a \in \Z^n} w_a |c_a|^2` after
  stating norm equivalence; under line 88's derivative norm and
  $e_a(x) = e^{-2\pi i \langle a, x \rangle}$, the two norms are equivalent up to explicit
  $(2\pi)^{2|\alpha|}$ and multinomial factors (`norm_sq_ofContDiffPeriodic_le`,
  `le_norm_sq_ofContDiffPeriodic`), not equal for $m \ge 1$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2401_07734

/-! ### 1. Multi-indices `c₀(ℤⁿ)` -/

section MultiIndices

variable {n : ℕ}

/-- The algebraic degree `d_a` of `a : Multiset (Fin n → ℤ)` is its cardinality. -/
def algebraicDegree (a : Multiset (Fin n → ℤ)) : ℕ := a.card

theorem algebraicDegree_def (a : Multiset (Fin n → ℤ)) : algebraicDegree a = a.card := by rfl
@[simp] theorem algebraicDegree_zero : algebraicDegree (0 : Multiset (Fin n → ℤ)) = 0 := by rfl
@[simp] theorem algebraicDegree_singleton (v : Fin n → ℤ) :
    algebraicDegree ({v} : Multiset (Fin n → ℤ)) = 1 := by simp [algebraicDegree_def]
@[simp] theorem algebraicDegree_add (a b : Multiset (Fin n → ℤ)) :
    algebraicDegree (a + b) = algebraicDegree a + algebraicDegree b := Multiset.card_add a b
@[simp] theorem algebraicDegree_cons (v : Fin n → ℤ) (a : Multiset (Fin n → ℤ)) :
    algebraicDegree (v ::ₘ a) = algebraicDegree a + 1 := Multiset.card_cons v a
@[simp] theorem algebraicDegree_map_neg (a : Multiset (Fin n → ℤ)) :
    algebraicDegree (a.map (-·)) = algebraicDegree a := Multiset.card_map _ a

/-- The harmonic degree `δ_a` of `a : Multiset (Fin n → ℤ)` (`0` when `a = 0`). -/
def harmonicDegree (a : Multiset (Fin n → ℤ)) : ℕ :=
  a.toFinset.sup fun v ↦ Finset.univ.sup fun i ↦ (v i).natAbs

theorem harmonicDegree_def (a : Multiset (Fin n → ℤ)) :
    harmonicDegree a = a.toFinset.sup fun v ↦ Finset.univ.sup fun i ↦ (v i).natAbs := by rfl
@[simp] theorem harmonicDegree_zero : harmonicDegree (0 : Multiset (Fin n → ℤ)) = 0 := by
  simp [harmonicDegree_def]
@[simp] theorem harmonicDegree_singleton (v : Fin n → ℤ) :
    harmonicDegree ({v} : Multiset (Fin n → ℤ)) = Finset.univ.sup fun i ↦ (v i).natAbs := by
  simp [harmonicDegree_def]

theorem natAbs_le_harmonicDegree {a : Multiset (Fin n → ℤ)} {v : Fin n → ℤ} (hv : v ∈ a)
    (i : Fin n) : (v i).natAbs ≤ harmonicDegree a := by
  rw [harmonicDegree_def]
  exact (Finset.le_sup (f := fun j ↦ (v j).natAbs) (Finset.mem_univ i)).trans
    (Finset.le_sup (f := fun w ↦ Finset.univ.sup fun j ↦ (w j).natAbs)
      (Multiset.mem_toFinset.2 hv))

theorem harmonicDegree_le_iff {a : Multiset (Fin n → ℤ)} {d : ℕ} :
    harmonicDegree a ≤ d ↔ ∀ v ∈ a, ∀ i : Fin n, (v i).natAbs ≤ d := by
  rw [harmonicDegree_def, Finset.sup_le_iff]
  simp only [Multiset.mem_toFinset, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

@[simp] theorem harmonicDegree_add (a b : Multiset (Fin n → ℤ)) :
    harmonicDegree (a + b) = max (harmonicDegree a) (harmonicDegree b) := by
  apply le_antisymm
  · rw [harmonicDegree_le_iff]; rintro v hv i
    rcases Multiset.mem_add.1 hv with h | h
    · exact (natAbs_le_harmonicDegree h i).trans (le_max_left _ _)
    · exact (natAbs_le_harmonicDegree h i).trans (le_max_right _ _)
  · refine max_le ?_ ?_ <;> rw [harmonicDegree_le_iff] <;> intro v hv i
    · exact natAbs_le_harmonicDegree (Multiset.mem_add.2 (Or.inl hv)) i
    · exact natAbs_le_harmonicDegree (Multiset.mem_add.2 (Or.inr hv)) i

@[simp] theorem harmonicDegree_map_neg (a : Multiset (Fin n → ℤ)) :
    harmonicDegree (a.map (-·)) = harmonicDegree a := by
  apply le_antisymm <;> rw [harmonicDegree_le_iff] <;> intro v hv i
  · obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hv
    simpa only [Pi.neg_apply, Int.natAbs_neg] using natAbs_le_harmonicDegree hw i
  · have hm : -v ∈ a.map (fun w : Fin n → ℤ ↦ -w) := Multiset.mem_map_of_mem _ hv
    simpa only [Pi.neg_apply, Int.natAbs_neg] using natAbs_le_harmonicDegree hm i

end MultiIndices

/-! ### 2. Sobolev Weights -/

section Weights

/-- The Fourier Sobolev weight `w_a = (1 + ∑ i, a_i^2) ^ m` for `a : Fin n → ℤ`. -/
def sobolevWeight (n m : ℕ) (a : Fin n → ℤ) : ℝ := (1 + ∑ i : Fin n, (a i : ℝ) ^ 2) ^ m
theorem sobolevWeight_def (n m : ℕ) (a : Fin n → ℤ) :
    sobolevWeight n m a = (1 + ∑ i : Fin n, (a i : ℝ) ^ 2) ^ m := by rfl

private theorem one_le_one_add_sum_sq (n : ℕ) (a : Fin n → ℤ) :
    1 ≤ 1 + ∑ i : Fin n, (a i : ℝ) ^ 2 :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem one_le_sobolevWeight (n m : ℕ) (a : Fin n → ℤ) : 1 ≤ sobolevWeight n m a :=
  one_le_pow₀ (one_le_one_add_sum_sq n a)
theorem sobolevWeight_pos (n m : ℕ) (a : Fin n → ℤ) : 0 < sobolevWeight n m a :=
  zero_lt_one.trans_le (one_le_sobolevWeight n m a)
theorem sobolevWeight_nonneg (n m : ℕ) (a : Fin n → ℤ) : 0 ≤ sobolevWeight n m a :=
  (sobolevWeight_pos n m a).le
@[simp] theorem sobolevWeight_zero (n m : ℕ) : sobolevWeight n m 0 = 1 := by
  simp [sobolevWeight_def]
@[simp] theorem sobolevWeight_zero_order (n : ℕ) (a : Fin n → ℤ) : sobolevWeight n 0 a = 1 := by
  simp [sobolevWeight_def]
@[simp] theorem sobolevWeight_neg (n m : ℕ) (a : Fin n → ℤ) :
    sobolevWeight n m (-a) = sobolevWeight n m a := by simp [sobolevWeight_def]

theorem norm_sqrt_sobolevWeight (n m : ℕ) (a : Fin n → ℤ) :
    ‖Real.sqrt (sobolevWeight n m a)‖ = Real.sqrt (sobolevWeight n m a) :=
  Real.norm_of_nonneg (Real.sqrt_nonneg _)

/-- For `m ≥ 1`, `sobolevWeight n m a → ∞` along `cofinite`. -/
theorem sobolevWeight_tendsto_atTop {n m : ℕ} (hm : 1 ≤ m) :
    Tendsto (sobolevWeight n m) cofinite atTop := by
  rw [tendsto_atTop]; intro R
  obtain ⟨N, hN⟩ := exists_nat_ge (max R 1)
  have h1N : (1 : ℝ) ≤ (N : ℝ) := (le_max_right R 1).trans hN
  let S : Set (Fin n → ℤ) := {a | ∀ i : Fin n, a i ∈ Set.Icc (-(N : ℤ)) (N : ℤ)}
  have hS : S.Finite := Set.Finite.pi' fun _ ↦ Set.finite_Icc _ _
  rw [eventually_cofinite]; refine hS.subset fun a ha ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at ha
  have ha1 : 1 + ∑ i : Fin n, (a i : ℝ) ^ 2 ≤ sobolevWeight n m a := by
    rw [sobolevWeight_def]; exact le_self_pow₀ (one_le_one_add_sum_sq n a) (by omega)
  have haN : ∑ i : Fin n, (a i : ℝ) ^ 2 < (N : ℝ) := by linarith [le_max_left R 1]
  intro i
  have hi : (a i : ℝ) ^ 2 < (N : ℝ) ^ 2 := lt_of_lt_of_le
    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j : ℝ)) (Finset.mem_univ i)).trans_lt haN)
    (by nlinarith)
  have h1 : |(a i : ℝ)| < (N : ℝ) := by
    rw [← Real.sqrt_sq_eq_abs, Real.sqrt_lt' (by linarith)]; exact hi
  exact Set.mem_Icc.2 (abs_le.1 (by exact_mod_cast (by simpa using h1.le : ((|a i| : ℤ) : ℝ) ≤ N)))

private theorem tendsto_inv_sqrt_sobolevWeight_zero {n m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun a : Fin n → ℤ ↦ (Real.sqrt (sobolevWeight n m a))⁻¹) cofinite (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (sobolevWeight_tendsto_atTop hm))

end Weights

/-! ### 3. The Periodic Torus Sobolev Space `TorusSobolev n m` -/

/-- The Sobolev Hilbert space `H^m(Tⁿ; ℂ)` with finite weighted `ℓ²` norm. -/
@[ext]
structure TorusSobolev (n m : ℕ) where
  /-- Fourier coefficient sequence `c_a = ⟨f, e_a⟩_{L²}` indexed by `Fin n → ℤ`. -/
  coeff : (Fin n → ℤ) → ℂ
  memℓp : Memℓp (fun a ↦ Real.sqrt (sobolevWeight n m a) • coeff a) 2

section TorusSobolevSpace

variable {n m : ℕ}

theorem coeff_injective : Function.Injective (TorusSobolev.coeff (n := n) (m := m)) :=
  fun _ _ ↦ TorusSobolev.ext

instance : Zero (TorusSobolev n m) :=
  ⟨⟨0, by simp only [Pi.zero_apply, smul_zero]; exact zero_memℓp⟩⟩
instance : Add (TorusSobolev n m) :=
  ⟨fun f g ↦ ⟨f.coeff + g.coeff, by convert f.memℓp.add g.memℓp using 1; ext a; simp [smul_add]⟩⟩
instance : Neg (TorusSobolev n m) :=
  ⟨fun f ↦ ⟨-f.coeff, by convert f.memℓp.neg using 1; ext a; simp⟩⟩
instance : Sub (TorusSobolev n m) :=
  ⟨fun f g ↦ ⟨f.coeff - g.coeff, by convert f.memℓp.sub g.memℓp using 1; ext a; simp [smul_sub]⟩⟩
instance : SMul ℂ (TorusSobolev n m) :=
  ⟨fun c f ↦ ⟨c • f.coeff, by
    convert f.memℓp.const_smul c using 1
    ext a; simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]; ring⟩⟩
instance : SMul ℕ (TorusSobolev n m) := ⟨fun k f ↦ (k : ℂ) • f⟩
instance : SMul ℤ (TorusSobolev n m) := ⟨fun k f ↦ (k : ℂ) • f⟩

@[simp] theorem zero_coeff (a : Fin n → ℤ) : (0 : TorusSobolev n m).coeff a = 0 := by rfl
@[simp] theorem add_coeff (f g : TorusSobolev n m) (a : Fin n → ℤ) :
    (f + g).coeff a = f.coeff a + g.coeff a := by rfl
@[simp] theorem neg_coeff (f : TorusSobolev n m) (a : Fin n → ℤ) :
    (-f).coeff a = -f.coeff a := by rfl
@[simp] theorem sub_coeff (f g : TorusSobolev n m) (a : Fin n → ℤ) :
    (f - g).coeff a = f.coeff a - g.coeff a := by rfl
@[simp] theorem smul_coeff (c : ℂ) (f : TorusSobolev n m) (a : Fin n → ℤ) :
    (c • f).coeff a = c * f.coeff a := by rfl

instance : AddCommGroup (TorusSobolev n m) :=
  coeff_injective.addCommGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ funext fun _ ↦ Nat.cast_smul_eq_nsmul ℂ _ _)
    (fun _ _ ↦ funext fun _ ↦ Int.cast_smul_eq_zsmul ℂ _ _)
instance : Module ℂ (TorusSobolev n m) :=
  coeff_injective.module ℂ ⟨⟨TorusSobolev.coeff, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl
@[simp] theorem real_smul_coeff (r : ℝ) (f : TorusSobolev n m) (a : Fin n → ℤ) :
    (r • f).coeff a = (r : ℂ) * f.coeff a := by rw [← Complex.coe_smul, smul_coeff]

private def coeffLinearMap : TorusSobolev n m →ₗ[ℂ] (Fin n → ℤ) → ℂ where
  toFun := TorusSobolev.coeff; map_add' _ _ := rfl; map_smul' _ _ := rfl

private def toℓ2Raw (f : TorusSobolev n m) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  ⟨fun a ↦ Real.sqrt (sobolevWeight n m a) • f.coeff a, f.memℓp⟩
private def ofℓ2Raw (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) : TorusSobolev n m where
  coeff a := (Real.sqrt (sobolevWeight n m a))⁻¹ • c a
  memℓp := by
    convert lp.memℓp c using 1; ext a
    have hne : (Real.sqrt (sobolevWeight n m a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sobolevWeight_pos n m a)).ne'
    simp only [Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Linear equivalence between `TorusSobolev n m` and `ℓ²(ℤⁿ, ℂ)`. -/
def toℓ2Equiv : TorusSobolev n m ≃ₗ[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 where
  toFun := toℓ2Raw
  map_add' f g := by
    ext a
    change (Real.sqrt (sobolevWeight n m a) : ℂ) * (f.coeff a + g.coeff a) =
      (Real.sqrt (sobolevWeight n m a) : ℂ) * f.coeff a +
        (Real.sqrt (sobolevWeight n m a) : ℂ) * g.coeff a
    ring
  map_smul' c f := by
    ext a
    change (Real.sqrt (sobolevWeight n m a) : ℂ) * (c * f.coeff a) =
      c * ((Real.sqrt (sobolevWeight n m a) : ℂ) * f.coeff a)
    ring
  invFun := ofℓ2Raw
  left_inv f := by
    ext a
    have hne : (Real.sqrt (sobolevWeight n m a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sobolevWeight_pos n m a)).ne'
    simp [toℓ2Raw, ofℓ2Raw, Complex.real_smul, ← mul_assoc, hne]
  right_inv c := by
    ext a
    have hne : (Real.sqrt (sobolevWeight n m a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (sobolevWeight_pos n m a)).ne'
    simp [toℓ2Raw, ofℓ2Raw, Complex.real_smul, ← mul_assoc, hne]

instance : NormedAddCommGroup (TorusSobolev n m) :=
  NormedAddCommGroup.induced _ _ (toℓ2Equiv : TorusSobolev n m ≃ₗ[ℂ] _) toℓ2Equiv.injective
instance : NormedSpace ℂ (TorusSobolev n m) :=
  NormedSpace.induced ℂ _ _ (toℓ2Equiv : TorusSobolev n m ≃ₗ[ℂ] _)
instance : InnerProductSpace ℂ (TorusSobolev n m) :=
  InnerProductSpace.induced (toℓ2Equiv : TorusSobolev n m ≃ₗ[ℂ] _)

/-- Isometric `ℂ`-linear equivalence between `TorusSobolev n m` and `ℓ²(ℤⁿ, ℂ)`. -/
def toℓ2ₗᵢ : TorusSobolev n m ≃ₗᵢ[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  { toℓ2Equiv with norm_map' := fun _ ↦ rfl }

@[simp] theorem toℓ2ₗᵢ_apply (f : TorusSobolev n m) (a : Fin n → ℤ) :
    toℓ2ₗᵢ f a = (Real.sqrt (sobolevWeight n m a) : ℂ) * f.coeff a := by
  change (toℓ2Raw f) a = _; simp [toℓ2Raw, Complex.real_smul]
@[simp] theorem toℓ2ₗᵢ_symm_coeff (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (a : Fin n → ℤ) :
    ((toℓ2ₗᵢ (n := n) (m := m)).symm c).coeff a =
      ((Real.sqrt (sobolevWeight n m a))⁻¹ : ℂ) * c a := by
  change (ofℓ2Raw c).coeff a = _; simp [ofℓ2Raw, Complex.real_smul]
theorem norm_toℓ2ₗᵢ (f : TorusSobolev n m) : ‖toℓ2ₗᵢ f‖ = ‖f‖ := by rfl
theorem inner_toℓ2ₗᵢ (f g : TorusSobolev n m) : ⟪toℓ2ₗᵢ f, toℓ2ₗᵢ g⟫_ℂ = ⟪f, g⟫_ℂ := by rfl

instance : CompleteSpace (TorusSobolev n m) :=
  (toℓ2ₗᵢ (n := n) (m := m)).toIsometryEquiv.completeSpace_iff.2 inferInstance
instance : TopologicalSpace.SeparableSpace (TorusSobolev n m) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  have : SecondCountableTopology (TorusSobolev n m) :=
    (toℓ2ₗᵢ (n := n) (m := m)).toHomeomorph.isInducing.secondCountableTopology
  infer_instance
instance instMeasurableSpaceTorusSobolev (n m : ℕ) : MeasurableSpace (TorusSobolev n m) :=
  borel (TorusSobolev n m)
instance instBorelSpaceTorusSobolev (n m : ℕ) : BorelSpace (TorusSobolev n m) := ⟨rfl⟩
/-- Scoped Borel measurable space instance on `ℓ²(ℤⁿ, ℂ)`. -/
scoped instance instMeasurableSpaceLp (n : ℕ) : MeasurableSpace (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
  borel (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
/-- Scoped `BorelSpace` witness for `instMeasurableSpaceLp`. -/
scoped instance instBorelSpaceLp (n : ℕ) : BorelSpace (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) := ⟨rfl⟩

private theorem hasSum_sq_sqrt_weight_mul_norm_coeff (f : TorusSobolev n m) :
    HasSum (fun a ↦ (Real.sqrt (sobolevWeight n m a) * ‖f.coeff a‖) ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (toℓ2ₗᵢ f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, toℓ2ₗᵢ_apply, norm_mul, Complex.norm_real,
    norm_sqrt_sobolevWeight, norm_toℓ2ₗᵢ] using h

theorem hasSum_norm_sq (f : TorusSobolev n m) :
    HasSum (fun a ↦ sobolevWeight n m a * ‖f.coeff a‖ ^ 2) (‖f‖ ^ 2) := by
  convert hasSum_sq_sqrt_weight_mul_norm_coeff f using 2 with a
  rw [mul_pow, Real.sq_sqrt (sobolevWeight_nonneg n m a)]

/-- **Proposition 1 (weighted Fourier norm)**:
`‖f‖ ^ 2 = ∑' a, sobolevWeight n m a * ‖f.coeff a‖ ^ 2`. -/
theorem norm_sq_eq_tsum_weighted (f : TorusSobolev n m) :
    ‖f‖ ^ 2 = ∑' a : Fin n → ℤ, sobolevWeight n m a * ‖f.coeff a‖ ^ 2 :=
  (hasSum_norm_sq f).tsum_eq.symm

theorem hasSum_inner (f g : TorusSobolev n m) :
    HasSum (fun a ↦ (sobolevWeight n m a : ℂ) * starRingEnd ℂ (f.coeff a) * g.coeff a)
      ⟪f, g⟫_ℂ := by
  rw [← inner_toℓ2ₗᵢ f g]; convert lp.hasSum_inner (toℓ2ₗᵢ f) (toℓ2ₗᵢ g) using 1; ext a
  rw [toℓ2ₗᵢ_apply, toℓ2ₗᵢ_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    show (Real.sqrt (sobolevWeight n m a) : ℂ) * g.coeff a *
      ((Real.sqrt (sobolevWeight n m a) : ℂ) * starRingEnd ℂ (f.coeff a)) =
      ((Real.sqrt (sobolevWeight n m a) * Real.sqrt (sobolevWeight n m a) : ℝ) : ℂ) *
        starRingEnd ℂ (f.coeff a) * g.coeff a by push_cast; ring,
    Real.mul_self_sqrt (sobolevWeight_nonneg n m a)]

theorem norm_coeff_le (f : TorusSobolev n m) (a : Fin n → ℤ) :
    Real.sqrt (sobolevWeight n m a) * ‖f.coeff a‖ ≤ ‖f‖ := by
  have h := lp.norm_apply_le_norm (by norm_num) (toℓ2ₗᵢ f) a
  simpa only [toℓ2ₗᵢ_apply, norm_mul, Complex.norm_real, norm_sqrt_sobolevWeight, norm_toℓ2ₗᵢ]
    using h

/-- Continuous `ℂ`-linear evaluation of the `a`-th Fourier coefficient on `TorusSobolev n m`. -/
def coeffCLM (n m : ℕ) (a : Fin n → ℤ) : TorusSobolev n m →L[ℂ] ℂ :=
  (LinearMap.proj a ∘ₗ coeffLinearMap).mkContinuous (Real.sqrt (sobolevWeight n m a))⁻¹ fun f ↦ by
    change ‖f.coeff a‖ ≤ (Real.sqrt (sobolevWeight n m a))⁻¹ * ‖f‖
    rw [le_inv_mul_iff₀ (Real.sqrt_pos.2 (sobolevWeight_pos n m a))]; exact norm_coeff_le f a

@[simp] theorem coeffCLM_apply (n m : ℕ) (a : Fin n → ℤ) (f : TorusSobolev n m) :
    coeffCLM n m a f = f.coeff a := by rfl

private theorem sqrt_weight_smul_piSingle (n m : ℕ) (a b : Fin n → ℤ) (z : ℂ) :
    Real.sqrt (sobolevWeight n m b) • (Pi.single a z : (Fin n → ℤ) → ℂ) b =
      lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 a (Real.sqrt (sobolevWeight n m a) • z) b := by
  rcases eq_or_ne b a with rfl | hb <;> simp [*]

/-- Single-mode Fourier element in `TorusSobolev n m` with value `z` at mode `a`. -/
def single (n m : ℕ) (a : Fin n → ℤ) (z : ℂ) : TorusSobolev n m where
  coeff := Pi.single a z
  memℓp := by
    convert lp.memℓp
      (lp.single (E := fun _ : Fin n → ℤ ↦ ℂ) 2 a (Real.sqrt (sobolevWeight n m a) • z)) using 1
    exact funext fun b ↦ sqrt_weight_smul_piSingle n m a b z

@[simp] theorem single_coeff (n m : ℕ) (a b : Fin n → ℤ) (z : ℂ) :
    (single n m a z).coeff b = if b = a then z else 0 := by
  change (Pi.single a z : (Fin n → ℤ) → ℂ) b = _; simp [Pi.single_apply]
@[simp] theorem toℓ2ₗᵢ_single (n m : ℕ) (a : Fin n → ℤ) (z : ℂ) :
    toℓ2ₗᵢ (single n m a z) = lp.single 2 a (Real.sqrt (sobolevWeight n m a) • z) :=
  lp.ext (funext fun b ↦ sqrt_weight_smul_piSingle n m a b z)
@[simp] theorem norm_single (n m : ℕ) (a : Fin n → ℤ) (z : ℂ) :
    ‖single n m a z‖ = Real.sqrt (sobolevWeight n m a) * ‖z‖ := by
  rw [← norm_toℓ2ₗᵢ, toℓ2ₗᵢ_single, lp.norm_single (by norm_num), norm_smul,
    norm_sqrt_sobolevWeight]
@[simp] theorem single_zero (n m : ℕ) (a : Fin n → ℤ) : single n m a 0 = 0 := by ext b; simp

/-- Continuous `ℂ`-linear single-mode embedding `ℂ →L[ℂ] TorusSobolev n m`. -/
def singleCLM (n m : ℕ) (a : Fin n → ℤ) : ℂ →L[ℂ] TorusSobolev n m :=
  LinearMap.mkContinuous
    { toFun := single n m a
      map_add' := fun _ _ ↦ by ext b; simp only [add_coeff, single_coeff]; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by
        ext b; simp only [smul_coeff, single_coeff, RingHom.id_apply]; split_ifs <;> simp }
    (Real.sqrt (sobolevWeight n m a)) fun z ↦ by change ‖single n m a z‖ ≤ _; rw [norm_single]

@[simp] theorem singleCLM_apply (n m : ℕ) (a : Fin n → ℤ) (z : ℂ) :
    singleCLM n m a z = single n m a z := by rfl

theorem hasSum_single (f : TorusSobolev n m) : HasSum (fun a ↦ single n m a (f.coeff a)) f := by
  have h := (lp.hasSum_single (p := 2) (by norm_num) (toℓ2ₗᵢ f)).mapL
    ((toℓ2ₗᵢ (n := n) (m := m)).symm.toContinuousLinearEquiv : _ →L[ℂ] TorusSobolev n m)
  convert h using 1
  · funext a; apply toℓ2ₗᵢ.injective
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      toℓ2ₗᵢ_single]
    rw [LinearIsometryEquiv.apply_symm_apply]; simp [Complex.real_smul]
  · simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    exact (toℓ2ₗᵢ.symm_apply_apply f).symm

instance : Nontrivial (TorusSobolev n m) :=
  ⟨⟨single n m 0 1, 0, fun h ↦ by
    have h0 := congrArg (fun f : TorusSobolev n m ↦ f.coeff 0) h; simp at h0⟩⟩

private theorem hasSum_sq_sqrt_weight_conj (f : TorusSobolev n m) :
    HasSum (fun a ↦ (Real.sqrt (sobolevWeight n m a) * ‖starRingEnd ℂ (f.coeff (-a))‖) ^ 2)
      (‖f‖ ^ 2) := by
  have h := (Equiv.neg (Fin n → ℤ)).hasSum_iff.2 (hasSum_sq_sqrt_weight_mul_norm_coeff f)
  simpa only [Function.comp_def, Equiv.neg_apply, sobolevWeight_neg, Complex.norm_conj] using h

/-- Pointwise complex conjugation in Fourier space on `TorusSobolev n m`. -/
def conj (f : TorusSobolev n m) : TorusSobolev n m where
  coeff a := starRingEnd ℂ (f.coeff (-a))
  memℓp := by
    rw [memℓp_gen_iff (by norm_num)]
    convert (hasSum_sq_sqrt_weight_conj f).summable using 1; ext a
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, norm_smul, norm_sqrt_sobolevWeight]

@[simp] theorem conj_coeff (f : TorusSobolev n m) (a : Fin n → ℤ) :
    (conj f).coeff a = starRingEnd ℂ (f.coeff (-a)) := by rfl
@[simp] theorem conj_conj (f : TorusSobolev n m) : conj (conj f) = f := by ext a; simp
@[simp] theorem norm_conj (f : TorusSobolev n m) : ‖conj f‖ = ‖f‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    ((hasSum_sq_sqrt_weight_mul_norm_coeff (conj f)).unique (hasSum_sq_sqrt_weight_conj f))
@[simp] theorem conj_add (f g : TorusSobolev n m) : conj (f + g) = conj f + conj g := by ext a; simp
@[simp] theorem conj_smul (c : ℂ) (f : TorusSobolev n m) :
    conj (c • f) = starRingEnd ℂ c • conj f := by ext a; simp

end TorusSobolevSpace

/-! ### 4. Connections to `PeriodicBox`, Fourier Transform `F`, `L²(Tⁿ)`, and Compact `W` -/

section LayerConnections

private theorem periodicBox_normWeight_one_sq (n m : ℕ) (a : Fin n → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ) a ^ 2 =
      (1 + (2 * Real.pi) ^ 2 * ∑ i : Fin n, (a i : ℝ) ^ 2) ^ m := by
  rw [PeriodicBox.normWeight_sq, PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one),
    Finset.prod_const_one, one_mul, PeriodicBox.freqSq_def]
  have hfreq (i : Fin n) :
      PeriodicBox.freq (fun _ : Fin n ↦ (1 : ℝ)) a i ^ 2 = (2 * Real.pi) ^ 2 * (a i : ℝ) ^ 2 := by
    rw [PeriodicBox.freq_of_pos zero_lt_one, div_one, mul_pow]
  simp_rw [hfreq, ← Finset.mul_sum, Real.rpow_natCast]

private theorem sobolevWeight_le_periodicBox_normWeight_sq (n m : ℕ) (a : Fin n → ℤ) :
    sobolevWeight n m a ≤ PeriodicBox.normWeight (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ) a ^ 2 := by
  rw [sobolevWeight_def, periodicBox_normWeight_one_sq]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  refine pow_le_pow_left₀ (by linarith [one_le_one_add_sum_sq n a]) ?_ m
  nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (a i : ℝ)]

private theorem periodicBox_normWeight_sq_le (n m : ℕ) (a : Fin n → ℤ) :
    PeriodicBox.normWeight (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ) a ^ 2 ≤
      ((2 * Real.pi) ^ m) ^ 2 * sobolevWeight n m a := by
  rw [periodicBox_normWeight_one_sq, sobolevWeight_def]
  have hpi : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hbase : 1 + (2 * Real.pi) ^ 2 * ∑ i : Fin n, (a i : ℝ) ^ 2 ≤
      (2 * Real.pi) ^ 2 * (1 + ∑ i : Fin n, (a i : ℝ) ^ 2) := by linarith
  calc (1 + (2 * Real.pi) ^ 2 * ∑ i : Fin n, (a i : ℝ) ^ 2) ^ m
      ≤ ((2 * Real.pi) ^ 2 * (1 + ∑ i : Fin n, (a i : ℝ) ^ 2)) ^ m :=
        pow_le_pow_left₀ (by positivity) hbase m
    _ = ((2 * Real.pi) ^ m) ^ 2 * (1 + ∑ i : Fin n, (a i : ℝ) ^ 2) ^ m := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]

private def toPeriodicBoxFun (n m : ℕ) (f : TorusSobolev n m) :
    PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ) where
  coeff := f.coeff
  memℓp := (f.memℓp.const_smul ((2 * Real.pi) ^ m)).mono' fun a ↦ by
    have hpi : 0 ≤ (2 * Real.pi) ^ m := pow_nonneg (by linarith [Real.pi_pos]) m
    have hle := Real.sqrt_le_sqrt (periodicBox_normWeight_sq_le n m a)
    rw [Real.sqrt_sq (PeriodicBox.normWeight_nonneg _ _ _), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hpi] at hle
    simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpi,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private def ofPeriodicBoxFun (n m : ℕ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ)) : TorusSobolev n m where
  coeff := u.coeff
  memℓp := u.memℓp.mono' fun a ↦ by
    have hle := (Real.sqrt_le_sqrt (sobolevWeight_le_periodicBox_normWeight_sq n m a)).trans_eq
      (Real.sqrt_sq (PeriodicBox.normWeight_nonneg _ _ _))
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_nonneg (PeriodicBox.normWeight_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem norm_toPeriodicBoxFun_le (n m : ℕ) (f : TorusSobolev n m) :
    ‖toPeriodicBoxFun n m f‖ ≤ (2 * Real.pi) ^ m * ‖f‖ := by
  have hsq : ‖toPeriodicBoxFun n m f‖ ^ 2 ≤ ((2 * Real.pi) ^ m * ‖f‖) ^ 2 := by
    rw [PeriodicBox.norm_sq_eq_tsum, PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one),
      Finset.prod_const_one, one_mul, mul_pow, norm_sq_eq_tsum_weighted, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun a ↦ ?_) ?_ ((hasSum_norm_sq f).summable.mul_left _)
    · have hnw := periodicBox_normWeight_sq_le n m a
      rw [PeriodicBox.normWeight_sq, PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one),
        Finset.prod_const_one, one_mul] at hnw
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hnw (sq_nonneg _)
    · have h := (PeriodicBox.hasSum_norm_sq (toPeriodicBoxFun n m f)).summable
      simpa [PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one)] using h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

private theorem norm_ofPeriodicBoxFun_le (n m : ℕ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ)) :
    ‖ofPeriodicBoxFun n m u‖ ≤ ‖u‖ := by
  have hsq : ‖ofPeriodicBoxFun n m u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [norm_sq_eq_tsum_weighted, PeriodicBox.norm_sq_eq_tsum,
      PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one), Finset.prod_const_one, one_mul]
    refine Summable.tsum_le_tsum (fun a ↦ ?_) (hasSum_norm_sq _).summable ?_
    · have hnw := sobolevWeight_le_periodicBox_normWeight_sq n m a
      rw [PeriodicBox.normWeight_sq, PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one),
        Finset.prod_const_one, one_mul] at hnw
      exact mul_le_mul_of_nonneg_right hnw (sq_nonneg _)
    · have h := (PeriodicBox.hasSum_norm_sq u).summable
      simpa [PeriodicBox.boxVol_eq_prod (fun _ ↦ zero_lt_one)] using h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Bi-Lipschitz continuous `ℂ`-linear equivalence between `TorusSobolev n m` and
`PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ)`. -/
def toPeriodicBoxSobolevEquiv (n m : ℕ) :
    TorusSobolev n m ≃L[ℂ] PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ) where
  toFun := toPeriodicBoxFun n m; invFun := ofPeriodicBoxFun n m
  map_add' _ _ := by ext a; rfl
  map_smul' _ _ := by ext a; rfl
  left_inv _ := by ext a; rfl
  right_inv _ := by ext a; rfl
  continuous_toFun :=
    (LinearMap.mkContinuous
      ({ toFun := toPeriodicBoxFun n m, map_add' := fun _ _ ↦ by ext a; rfl,
         map_smul' := fun _ _ ↦ by ext a; rfl } :
        TorusSobolev n m →ₗ[ℂ] PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ))
      ((2 * Real.pi) ^ m) (norm_toPeriodicBoxFun_le n m)).continuous
  continuous_invFun :=
    (LinearMap.mkContinuous
      ({ toFun := ofPeriodicBoxFun n m, map_add' := fun _ _ ↦ by ext a; rfl,
         map_smul' := fun _ _ ↦ by ext a; rfl } :
        PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ) →ₗ[ℂ] TorusSobolev n m)
      1 (fun u ↦ by simpa using norm_ofPeriodicBoxFun_le n m u)).continuous

@[simp] theorem toPeriodicBoxSobolevEquiv_coeff (n m : ℕ) (f : TorusSobolev n m)
    (a : Fin n → ℤ) : (toPeriodicBoxSobolevEquiv n m f).coeff a = f.coeff a := by rfl
@[simp] theorem toPeriodicBoxSobolevEquiv_symm_coeff (n m : ℕ)
    (u : PeriodicBox.PeriodicBoxSobolev (fun _ : Fin n ↦ (1 : ℝ)) (m : ℝ)) (a : Fin n → ℤ) :
    ((toPeriodicBoxSobolevEquiv n m).symm u).coeff a = u.coeff a := by rfl

theorem norm_le_norm_toPeriodicBoxSobolevEquiv (n m : ℕ) (f : TorusSobolev n m) :
    ‖f‖ ≤ ‖toPeriodicBoxSobolevEquiv n m f‖ := by
  have h : ofPeriodicBoxFun n m (toPeriodicBoxSobolevEquiv n m f) = f := by ext a; rfl
  rw [← h]; exact norm_ofPeriodicBoxFun_le n m _

theorem norm_toPeriodicBoxSobolevEquiv_le (n m : ℕ) (f : TorusSobolev n m) :
    ‖toPeriodicBoxSobolevEquiv n m f‖ ≤ (2 * Real.pi) ^ m * ‖f‖ :=
  norm_toPeriodicBoxFun_le n m f

private def fourierTransformFun (n m : ℕ) (f : TorusSobolev n m) :
    lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  ⟨f.coeff, f.memℓp.mono' fun a ↦ by
    rw [norm_smul, norm_sqrt_sobolevWeight]
    exact le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_sqrt.2 (one_le_sobolevWeight n m a))⟩

/-- The Fourier transform `F : TorusSobolev n m →L[ℂ] ℓ²(ℤⁿ, ℂ)` mapping `f` to `f.coeff`. -/
def fourierTransform (n m : ℕ) : TorusSobolev n m →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fourierTransformFun n m, map_add' := fun _ _ ↦ by ext a; rfl,
      map_smul' := fun _ _ ↦ by ext a; rfl }
    1 fun f ↦ by
      rw [one_mul]
      have hsq : ‖fourierTransformFun n m f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        have h1 := lp.hasSum_norm (p := 2) (by norm_num) (fourierTransformFun n m f)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
        exact hasSum_le (fun a ↦ le_mul_of_one_le_left (sq_nonneg _) (one_le_sobolevWeight n m a))
          h1 (hasSum_norm_sq f)
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

@[simp] theorem fourierTransform_apply (n m : ℕ) (f : TorusSobolev n m) (a : Fin n → ℤ) :
    fourierTransform n m f a = f.coeff a := by rfl

theorem norm_fourierTransform_le (n m : ℕ) (f : TorusSobolev n m) :
    ‖fourierTransform n m f‖ ≤ ‖f‖ :=
  ((fourierTransform n m).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (LinearMap.mkContinuous_norm_le _ zero_le_one _))

theorem fourierTransform_injective (n m : ℕ) :
    Function.Injective (fourierTransform n m) := fun _ _ hfg ↦ by
  ext a; simpa using congrArg (fun c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 ↦ c a) hfg

private def lpCastMeasure {α : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α} (h : μ₁ = μ₂) :
    Lp ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₂ := h ▸ LinearIsometryEquiv.refl ℂ (Lp ℂ 2 μ₁)

private theorem mFourierCoeff_lpCastMeasure {n : ℕ}
    {μ₁ μ₂ : Measure (UnitAddTorus (Fin n))} (h : μ₁ = μ₂) (f : Lp ℂ 2 μ₁) (a : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (lpCastMeasure h f) a = UnitAddTorus.mFourierCoeff f a := by
  subst h; rfl

private def mFourierReprVol (n : ℕ) :
    Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) ≃ₗᵢ[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  (lpCastMeasure (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n))).trans
    UnitAddTorus.mFourierBasis.repr

/-- Continuous `ℂ`-linear embedding `TorusSobolev n m →L[ℂ] L²(Tⁿ)` via
`UnitAddTorus.mFourierBasis`. -/
def toL2 (n m : ℕ) : TorusSobolev n m →L[ℂ] Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin n))) :=
  ((mFourierReprVol n).symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp (fourierTransform n m)

/-- The torus Fourier coefficients of `toL2 n m f` recover `f.coeff` (eq. `\eqref{exp}`). -/
@[simp] theorem mFourierCoeff_toL2 (n m : ℕ) (f : TorusSobolev n m) (a : Fin n → ℤ) :
    UnitAddTorus.mFourierCoeff (toL2 n m f) a = f.coeff a := by
  change UnitAddTorus.mFourierCoeff ((mFourierReprVol n).symm (fourierTransform n m f)) a =
    f.coeff a
  rw [← mFourierCoeff_lpCastMeasure
    (TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle (d := Fin n)),
    ← UnitAddTorus.mFourierBasis_repr]
  change (mFourierReprVol n) ((mFourierReprVol n).symm (fourierTransform n m f)) a = f.coeff a
  rw [LinearIsometryEquiv.apply_symm_apply, fourierTransform_apply]

theorem norm_toL2 (n m : ℕ) (f : TorusSobolev n m) : ‖toL2 n m f‖ = ‖fourierTransform n m f‖ :=
  (mFourierReprVol n).symm.norm_map _
theorem toL2_injective (n m : ℕ) : Function.Injective (toL2 n m) :=
  (mFourierReprVol n).symm.injective.comp (fourierTransform_injective n m)

/-- The bounded diagonal weight sequence `a ↦ (√w_a)⁻¹` in `ℓ^∞(ℤⁿ, ℂ)`. -/
def diagWeightSeq (n m : ℕ) : lp (fun _ : Fin n → ℤ ↦ ℂ) ∞ :=
  ⟨fun a ↦ ((Real.sqrt (sobolevWeight n m a))⁻¹ : ℂ), memℓp_infty ⟨1, by
    rintro _ ⟨a, rfl⟩; dsimp only
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (one_le_sobolevWeight n m a))⟩⟩

@[simp] theorem diagWeightSeq_apply (n m : ℕ) (a : Fin n → ℤ) :
    diagWeightSeq n m a = ((Real.sqrt (sobolevWeight n m a))⁻¹ : ℂ) := by rfl

/-- The diagonal operator `W : ℓ²(ℤⁿ, ℂ) →L[ℂ] ℓ²(ℤⁿ, ℂ)` multiplying by `1 / √w_a`. -/
def diagWeightOp (n m : ℕ) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin n → ℤ ↦ ℂ) 2 :=
  lp.diagonalCLM (diagWeightSeq n m)

@[simp] theorem diagWeightOp_apply (n m : ℕ) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    (a : Fin n → ℤ) :
    diagWeightOp n m c a = ((Real.sqrt (sobolevWeight n m a))⁻¹ : ℂ) * c a := by
  change lp.diagonalCLM (diagWeightSeq n m) c a = _; rw [lp.diagonalCLM_apply, diagWeightSeq_apply]

theorem norm_diagWeightOp_le (n m : ℕ) : ‖diagWeightOp n m‖ ≤ 1 := by
  change ‖lp.diagonalCLM (diagWeightSeq n m)‖ ≤ 1; rw [lp.norm_diagonalCLM]
  refine lp.norm_le_of_forall_le zero_le_one fun a ↦ ?_
  rw [diagWeightSeq_apply, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (one_le_sobolevWeight n m a))

/-- Compactness of the diagonal weight operator `W` when `1 ≤ m`. -/
theorem isCompactOperator_diagWeightOp (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsCompactOperator (diagWeightOp n m) := by
  change IsCompactOperator (lp.diagonalCLM (diagWeightSeq n m))
  refine lp.isCompactOperator_diagonalCLM (diagWeightSeq n m) ?_
  simpa only [diagWeightSeq_apply, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] using tendsto_inv_sqrt_sobolevWeight_zero (n := n) hm

end LayerConnections

/-! ### 5. Classical `C^m` Periodic Derivative-Norm Equivalence (Proposition 1) -/

section ClassicalDerivativeEquivalence

private theorem fderiv_single_periodic_unit {n : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ 1 f)
    (hper : ∀ x (k : Fin n → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x)
    (j : Fin n) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    fderiv ℝ f (fun i ↦ x i + (k i : ℝ)) (Pi.single j 1) = fderiv ℝ f x (Pi.single j 1) := by
  let shift : Fin n → ℝ := fun i ↦ (k i : ℝ)
  have hd0 := ((hf.differentiable one_ne_zero (x + shift)).hasFDerivAt).comp x
    ((hasFDerivAt_id x).add_const shift)
  rw [ContinuousLinearMap.comp_id] at hd0
  have hfun : (f ∘ fun y ↦ id y + shift) = f := funext fun y ↦ hper y k
  rw [hfun] at hd0
  exact DFunLike.congr_fun
    (hd0.fderiv.symm.trans (hf.differentiable one_ne_zero x).hasFDerivAt.fderiv) (Pi.single j 1)

private def castBox {d : ℕ} {L₁ L₂ : Fin d → ℝ} {s₁ s₂ : ℝ} (hL : L₁ = L₂) (hs : s₁ = s₂) :
    PeriodicBox.PeriodicBoxSobolev L₁ s₁ ≃ₗᵢ[ℂ] PeriodicBox.PeriodicBoxSobolev L₂ s₂ :=
  hL ▸ hs ▸ LinearIsometryEquiv.refl ℂ (PeriodicBox.PeriodicBoxSobolev L₁ s₁)

private theorem castBox_coeff {d : ℕ} {L₁ L₂ : Fin d → ℝ} {s₁ s₂ : ℝ} (hL : L₁ = L₂)
    (hs : s₁ = s₂) (u : PeriodicBox.PeriodicBoxSobolev L₁ s₁) (a : Fin d → ℤ) :
    (castBox hL hs u).coeff a = u.coeff a := by subst hL hs; rfl

private theorem unitLengths_eq (n : ℕ) :
    (fun j : Fin n ↦ (1 : ℝ) - (0 : Fin n → ℝ) j) = fun _ ↦ (1 : ℝ) :=
  funext fun _ ↦ sub_zero 1

/-- Canonical embedding of a `C^m` `ℤⁿ`-periodic function on `ℝⁿ` into `TorusSobolev n m`. -/
def ofContDiffPeriodic {n m : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (k : Fin n → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x) : TorusSobolev n m :=
  (toPeriodicBoxSobolevEquiv n m).symm <| castBox (unitLengths_eq n) rfl <|
    PeriodicBox.ofContDiffPeriodic (0 : Fin n → ℝ) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) m hf
      (fun x k ↦ by simpa only [Pi.zero_apply, sub_zero, mul_one] using hper x k)

@[simp] theorem ofContDiffPeriodic_coeff {n m : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (k : Fin n → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x) (a : Fin n → ℤ) :
    (ofContDiffPeriodic hf hper).coeff a =
      PeriodicBox.boxFourierCoeff (0 : Fin n → ℝ) (fun _ ↦ 1) f a := by
  rw [ofContDiffPeriodic, toPeriodicBoxSobolevEquiv_symm_coeff, castBox_coeff,
    PeriodicBox.ofContDiffPeriodic_coeff]

/-- Recursive `L²`-norm squared of all derivatives up to order `m` on the unit cube `(0, 1)ⁿ`. -/
def derivativeNormSq {n : ℕ} : ℕ → ((Fin n → ℝ) → ℂ) → ℝ
  | 0, f => ∫ x in PeriodicBox.boxDomain (0 : Fin n → ℝ) (fun _ ↦ 1), ‖f x‖ ^ 2
  | m + 1, f => derivativeNormSq m f +
      ∑ j : Fin n, derivativeNormSq m (fun x ↦ fderiv ℝ f x (Pi.single j 1))

theorem derivativeNormSq_zero {n : ℕ} (f : (Fin n → ℝ) → ℂ) :
    derivativeNormSq 0 f =
      ∫ x in PeriodicBox.boxDomain (0 : Fin n → ℝ) (fun _ ↦ 1), ‖f x‖ ^ 2 := by rfl
theorem derivativeNormSq_succ {n m : ℕ} (f : (Fin n → ℝ) → ℂ) :
    derivativeNormSq (m + 1) f = derivativeNormSq m f +
      ∑ j : Fin n, derivativeNormSq m (fun x ↦ fderiv ℝ f x (Pi.single j 1)) := by rfl

private theorem norm_sq_periodicBox_ofContDiffPeriodic_zero {n : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ (0 : ℕ) f)
    (hper : ∀ x (k : Fin n → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x) :
    ‖PeriodicBox.ofContDiffPeriodic (0 : Fin n → ℝ) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) 0 hf
        (fun x k ↦ by simpa only [Pi.zero_apply, sub_zero, mul_one] using hper x k)‖ ^ 2 =
      derivativeNormSq 0 f := by
  have h01 : ∀ j : Fin n, (0 : Fin n → ℝ) j < (fun _ : Fin n ↦ (1 : ℝ)) j :=
    fun _ ↦ zero_lt_one
  have : IsFiniteMeasure (volume.restrict (PeriodicBox.boxDomain (0 : Fin n → ℝ) (fun _ ↦ 1))) :=
    PeriodicBox.isFiniteMeasure_boxDomain h01
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc).exists_isMaxOn
    ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ hf.continuous.norm.continuousOn
  have hmem : MemLp f 2 (volume.restrict (PeriodicBox.boxDomain (0 : Fin n → ℝ) (fun _ ↦ 1))) :=
    MemLp.of_bound hf.continuous.aestronglyMeasurable ‖f x₀‖ <| by
      filter_upwards [ae_restrict_mem (PeriodicBox.measurableSet_boxDomain _ _)] with x hx
      exact hx₀ fun j _ ↦ Set.Ioo_subset_Icc_self (PeriodicBox.mem_boxDomain.1 hx j)
  let u0 := castBox rfl (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)
    (PeriodicBox.ofContDiffPeriodic (0 : Fin n → ℝ) (fun _ ↦ 1) h01 0 hf
      (fun x k ↦ by simpa only [Pi.zero_apply, sub_zero, mul_one] using hper x k))
  have hL2 : PeriodicBox.toL2 (0 : Fin n → ℝ) (fun _ ↦ 1) h01 u0 = hmem.toLp f := by
    apply (PeriodicBox.toL2 (0 : Fin n → ℝ) (fun _ ↦ 1) h01).symm.injective; ext k
    rw [LinearIsometryEquiv.symm_apply_apply, PeriodicBox.toL2_symm_coeff, castBox_coeff,
      PeriodicBox.ofContDiffPeriodic_coeff, PeriodicBox.boxFourierCoeff_def,
      PeriodicBox.boxFourierCoeff_def]
    congr 1; exact integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
  have hn :
      ‖PeriodicBox.ofContDiffPeriodic (0 : Fin n → ℝ) (fun _ ↦ 1) h01 0 hf
          (fun x k ↦ by simpa only [Pi.zero_apply, sub_zero, mul_one] using hper x k)‖ ^ 2 =
        ‖hmem.toLp f‖ ^ 2 := by
    rw [← (castBox rfl (Nat.cast_zero : ((0 : ℕ) : ℝ) = 0)).norm_map,
      ← PeriodicBox.norm_toL2 _ _ h01 u0, hL2]
  rw [hn, ← @inner_self_eq_norm_sq ℂ, L2.inner_def]
  have hint :
      (∫ x in PeriodicBox.boxDomain (0 : Fin n → ℝ) (fun _ ↦ 1),
          ⟪(hmem.toLp f : (Fin n → ℝ) → ℂ) x, (hmem.toLp f : (Fin n → ℝ) → ℂ) x⟫_ℂ) =
        ∫ x in PeriodicBox.boxDomain (0 : Fin n → ℝ) (fun _ ↦ 1), ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    refine integral_congr_ae (hmem.coeFn_toLp.mono fun x hx ↦ ?_)
    dsimp only at hx ⊢; rw [hx, RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hint, integral_complex_ofReal, derivativeNormSq_zero]; exact Complex.ofReal_re _

/-- Exact identity equating the `PeriodicBoxSobolev 1 m` squared norm of a `C^m` periodic
function with `derivativeNormSq m f`. -/
theorem norm_sq_periodicBox_ofContDiffPeriodic {n m : ℕ} {f : (Fin n → ℝ) → ℂ}
    (hf : ContDiff ℝ m f) (hper : ∀ x (k : Fin n → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x) :
    ‖PeriodicBox.ofContDiffPeriodic (0 : Fin n → ℝ) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) m hf
        (fun x k ↦ by simpa only [Pi.zero_apply, sub_zero, mul_one] using hper x k)‖ ^ 2 =
      derivativeNormSq m f := by
  induction m generalizing f with
  | zero => exact norm_sq_periodicBox_ofContDiffPeriodic_zero hf hper
  | succ m ih =>
    have h01 : ∀ j : Fin n, (0 : Fin n → ℝ) j < (fun _ : Fin n ↦ (1 : ℝ)) j :=
      fun _ ↦ zero_lt_one
    have hm : ContDiff ℝ m f := hf.of_le (by exact_mod_cast Nat.le_succ m)
    have h1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    have hper' : ∀ x (k : Fin n → ℤ),
        f (fun i ↦ x i + (k i : ℝ) * ((1 : ℝ) - (0 : Fin n → ℝ) i)) = f x :=
      fun x k ↦ by simpa only [Pi.zero_apply, sub_zero, mul_one] using hper x k
    rw [PeriodicBox.norm_sq_ofContDiffPeriodic_succ (0 : Fin n → ℝ) (fun _ ↦ 1) h01 m hf hper',
      derivativeNormSq_succ]
    congr 1
    · exact ih hm hper
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hfj_raw := (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)).contDiff (n := (m : ℕ∞)).comp
        (hf.fderiv_right (m := m) (by exact_mod_cast le_rfl))
      exact (ih (f := (ContinuousLinearMap.apply ℝ ℂ (Pi.single j 1)) ∘ fderiv ℝ f)
        hfj_raw (fun x k ↦ by
          simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
            fderiv_single_periodic_unit h1 hper j x k)).trans (by rfl)

/-- **Proposition 1 (lower derivative-norm bound)**: for any `C^m` periodic function `f`,
`‖ofContDiffPeriodic hf hper‖ ^ 2 ≤ derivativeNormSq m f`. -/
theorem norm_sq_ofContDiffPeriodic_le {n m : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (k : Fin n → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x) :
    ‖ofContDiffPeriodic hf hper‖ ^ 2 ≤ derivativeNormSq m f := by
  have h1 := norm_le_norm_toPeriodicBoxSobolevEquiv n m (ofContDiffPeriodic hf hper)
  rw [ofContDiffPeriodic, ContinuousLinearEquiv.apply_symm_apply, (castBox _ _).norm_map] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rwa [norm_sq_periodicBox_ofContDiffPeriodic hf hper] at h2

/-- **Proposition 1 (upper derivative-norm bound)**: for any `C^m` periodic function `f`,
`derivativeNormSq m f ≤ (2 * Real.pi) ^ (2 * m) * ‖ofContDiffPeriodic hf hper‖ ^ 2`. -/
theorem le_norm_sq_ofContDiffPeriodic {n m : ℕ} {f : (Fin n → ℝ) → ℂ} (hf : ContDiff ℝ m f)
    (hper : ∀ x (k : Fin n → ℤ), f (fun i ↦ x i + (k i : ℝ)) = f x) :
    derivativeNormSq m f ≤ (2 * Real.pi) ^ (2 * m) * ‖ofContDiffPeriodic hf hper‖ ^ 2 := by
  have h1 := norm_toPeriodicBoxSobolevEquiv_le n m (ofContDiffPeriodic hf hper)
  rw [ofContDiffPeriodic, ContinuousLinearEquiv.apply_symm_apply, (castBox _ _).norm_map] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [norm_sq_periodicBox_ofContDiffPeriodic hf hper, mul_pow, ← pow_mul, mul_comm m 2] at h2
  exact h2

end ClassicalDerivativeEquivalence

/-! ### 6. Real-Valued Sobolev Subspace `TorusSobolevReal` and `LpReal` -/

section RealValuedSpace

/-- Closed `ℝ`-linear subspace `{f : TorusSobolev n m | ∀ a, f.coeff (-a) = star (f.coeff a)}`. -/
def torusSobolevRealSubmodule (n m : ℕ) : Submodule ℝ (TorusSobolev n m) where
  carrier := {f : TorusSobolev n m | ∀ a, f.coeff (-a) = star (f.coeff a)}
  zero_mem' a := by simp
  add_mem' hf hg a := by simp [hf a, hg a]
  smul_mem' r f hf a := by rw [real_smul_coeff, real_smul_coeff, hf a]; simp [Complex.conj_ofReal]

@[simp] theorem mem_torusSobolevRealSubmodule_iff (n m : ℕ) (f : TorusSobolev n m) :
    f ∈ torusSobolevRealSubmodule n m ↔ ∀ a, f.coeff (-a) = star (f.coeff a) := by rfl

theorem isClosed_torusSobolevRealSubmodule (n m : ℕ) :
    IsClosed (torusSobolevRealSubmodule n m : Set (TorusSobolev n m)) := by
  have heq : (torusSobolevRealSubmodule n m : Set (TorusSobolev n m)) =
      ⋂ a : Fin n → ℤ, {f | coeffCLM n m (-a) f = starRingEnd ℂ (coeffCLM n m a f)} := by
    ext f; change (∀ a, f.coeff (-a) = star (f.coeff a)) ↔ _; simp
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_eq (coeffCLM n m (-a)).continuous
    (Complex.continuous_conj.comp (coeffCLM n m a).continuous)

/-- The real Hilbert space of real-valued periodic Sobolev functions `H^m(Tⁿ; ℝ)`. -/
abbrev TorusSobolevReal (n m : ℕ) := ↥(torusSobolevRealSubmodule n m)

instance (n m : ℕ) : CompleteSpace (TorusSobolevReal n m) :=
  (isClosed_torusSobolevRealSubmodule n m).completeSpace_coe
instance (n m : ℕ) : TopologicalSpace.SeparableSpace (TorusSobolevReal n m) := inferInstance
instance (n m : ℕ) : Inner ℝ (TorusSobolevReal n m) where
  inner f g := (⟪(f : TorusSobolev n m), (g : TorusSobolev n m)⟫_ℂ).re
instance (n m : ℕ) : InnerProductSpace ℝ (TorusSobolevReal n m) where
  norm_sq_eq_re_inner f := by
    change ‖(f : TorusSobolev n m)‖ ^ 2 = (⟪(f : TorusSobolev n m), (f : TorusSobolev n m)⟫_ℂ).re
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (f : TorusSobolev n m)]; rfl
  conj_inner_symm f g := by
    change (⟪(g : TorusSobolev n m), (f : TorusSobolev n m)⟫_ℂ).re =
      (⟪(f : TorusSobolev n m), (g : TorusSobolev n m)⟫_ℂ).re
    rw [← inner_conj_symm]; exact (Complex.conj_re _).symm
  add_left f g h := by
    change (⟪(f : TorusSobolev n m) + g, h⟫_ℂ).re = _
    rw [inner_add_left, Complex.add_re]; rfl
  smul_left f g r := by
    change (⟪r • (f : TorusSobolev n m), g⟫_ℂ).re = _
    rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl

theorem TorusSobolevReal.coeff_neg_eq_star {n m : ℕ} (f : TorusSobolevReal n m) (a : Fin n → ℤ) :
    (f : TorusSobolev n m).coeff (-a) = star ((f : TorusSobolev n m).coeff a) := f.2 a
theorem TorusSobolevReal.mul_neg_eq_normSq {n m : ℕ} (f : TorusSobolevReal n m) (a : Fin n → ℤ) :
    (f : TorusSobolev n m).coeff a * (f : TorusSobolev n m).coeff (-a) =
      (Complex.normSq ((f : TorusSobolev n m).coeff a) : ℂ) := by
  rw [TorusSobolevReal.coeff_neg_eq_star, star_def, Complex.mul_conj]
theorem TorusSobolevReal.mul_neg_eq_norm_sq {n m : ℕ} (f : TorusSobolevReal n m) (a : Fin n → ℤ) :
    (f : TorusSobolev n m).coeff a * (f : TorusSobolev n m).coeff (-a) =
      ((‖(f : TorusSobolev n m).coeff a‖ ^ 2 : ℝ) : ℂ) := by
  rw [TorusSobolevReal.mul_neg_eq_normSq, Complex.normSq_eq_norm_sq]

/-- Closed `ℝ`-linear subspace of Hermitian-symmetric sequences in `ℓ²(ℤⁿ, ℂ)`. -/
def lpRealSubmodule (n : ℕ) : Submodule ℝ (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) where
  carrier := {c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2 | ∀ a, c (-a) = star (c a)}
  zero_mem' a := by simp
  add_mem' hc hd a := by simp [hc a, hd a]
  smul_mem' r c hc a := by
    have h1 : (r • c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (-a) = (r : ℂ) * c (-a) := by
      rw [← algebraMap_smul ℂ r c, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; rfl
    have h2 : (r • c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a = (r : ℂ) * c a := by
      rw [← algebraMap_smul ℂ r c, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; rfl
    rw [h1, h2, hc a]; simp [Complex.conj_ofReal]

@[simp] theorem mem_lpRealSubmodule_iff (n : ℕ) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    c ∈ lpRealSubmodule n ↔ ∀ a, c (-a) = star (c a) := by rfl

theorem isClosed_lpRealSubmodule (n : ℕ) :
    IsClosed (lpRealSubmodule n : Set (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) := by
  have heq : (lpRealSubmodule n : Set (lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
      ⋂ a : Fin n → ℤ, {c | lp.evalCLM ℂ (fun _ ↦ ℂ) 2 (-a) c =
        starRingEnd ℂ (lp.evalCLM ℂ (fun _ ↦ ℂ) 2 a c)} := by
    ext c; change (∀ a, c (-a) = star (c a)) ↔ _; simp
  rw [heq]
  exact isClosed_iInter fun a ↦ isClosed_eq (lp.evalCLM ℂ (fun _ ↦ ℂ) 2 (-a)).continuous
    (Complex.continuous_conj.comp (lp.evalCLM ℂ (fun _ ↦ ℂ) 2 a).continuous)

/-- The real Hilbert space of Hermitian-symmetric square-summable sequences `ℓ²_sym(ℤⁿ, ℂ)`. -/
abbrev LpReal (n : ℕ) := ↥(lpRealSubmodule n)

instance (n : ℕ) : CompleteSpace (LpReal n) := (isClosed_lpRealSubmodule n).completeSpace_coe
instance (n : ℕ) : TopologicalSpace.SeparableSpace (LpReal n) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
    lp.separableSpace ENNReal.ofNat_ne_top
  infer_instance
instance (n : ℕ) : Inner ℝ (LpReal n) where
  inner c d := (⟪(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2), (d : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)⟫_ℂ).re
instance (n : ℕ) : InnerProductSpace ℝ (LpReal n) where
  norm_sq_eq_re_inner c := by
    change ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ^ 2 =
      (⟪(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2), (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)⟫_ℂ).re
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)]; rfl
  conj_inner_symm c d := by
    change (⟪(d : lp (fun _ : Fin n → ℤ ↦ ℂ) 2), (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)⟫_ℂ).re =
      (⟪(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2), (d : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)⟫_ℂ).re
    rw [← inner_conj_symm]; exact (Complex.conj_re _).symm
  add_left c d e := by
    change (⟪(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) + d, e⟫_ℂ).re = _
    rw [inner_add_left, Complex.add_re]; rfl
  smul_left c d r := by
    change (⟪r • (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2), d⟫_ℂ).re = _
    rw [← algebraMap_smul ℂ r (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2), inner_smul_left,
      Complex.coe_algebraMap, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl

theorem LpReal.coeff_neg_eq_star {n : ℕ} (c : LpReal n) (a : Fin n → ℤ) :
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (-a) = star ((c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a) := c.2 a
theorem LpReal.mul_neg_eq_normSq {n : ℕ} (c : LpReal n) (a : Fin n → ℤ) :
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a * (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) (-a) =
      (Complex.normSq ((c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a) : ℂ) := by
  rw [LpReal.coeff_neg_eq_star, star_def, Complex.mul_conj]

/-- Restriction of `fourierTransform` to `TorusSobolevReal n m`. -/
def fourierTransformReal (n m : ℕ) : TorusSobolevReal n m →L[ℝ] LpReal n :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fourierTransform n m (f : TorusSobolev n m), fun a ↦ by
        simpa only [fourierTransform_apply] using f.2 a⟩
      map_add' := fun _ _ ↦ by ext a; rfl
      map_smul' := fun r f ↦ by
        apply Subtype.ext
        change fourierTransform n m (r • (f : TorusSobolev n m)) =
          r • fourierTransform n m (f : TorusSobolev n m)
        rw [show r • (f : TorusSobolev n m) = (r : ℂ) • (f : TorusSobolev n m) from rfl,
          map_smul, ← Complex.coe_algebraMap, algebraMap_smul] }
    1 fun f ↦ by rw [one_mul]; exact norm_fourierTransform_le n m (f : TorusSobolev n m)

@[simp] theorem coe_fourierTransformReal (n m : ℕ) (f : TorusSobolevReal n m) :
    (fourierTransformReal n m f : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      fourierTransform n m (f : TorusSobolev n m) := by rfl

theorem fourierTransformReal_injective (n m : ℕ) :
    Function.Injective (fourierTransformReal n m) := fun _ _ hfg ↦
  Subtype.ext (fourierTransform_injective n m (congrArg Subtype.val hfg))

/-- Restriction of the diagonal weight operator `W` to `LpReal n`. -/
def diagWeightOpReal (n m : ℕ) : LpReal n →L[ℝ] LpReal n :=
  LinearMap.mkContinuous
    { toFun := fun c ↦ ⟨diagWeightOp n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2), fun a ↦ by
        simp only [diagWeightOp_apply, sobolevWeight_neg, c.2 a, star_def, map_mul, map_inv₀,
          Complex.conj_ofReal]⟩
      map_add' := fun _ _ ↦ by ext a; simp
      map_smul' := fun r c ↦ by
        apply Subtype.ext
        change diagWeightOp n m (r • (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
          r • diagWeightOp n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
        rw [← algebraMap_smul ℂ r, map_smul, algebraMap_smul] }
    1 fun c ↦ by
      rw [one_mul]
      change ‖diagWeightOp n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤
        ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖
      exact ((diagWeightOp n m).le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_diagWeightOp_le n m))

@[simp] theorem coe_diagWeightOpReal (n m : ℕ) (c : LpReal n) :
    (diagWeightOpReal n m c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      diagWeightOp n m (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) := by rfl

/-- Compactness of `diagWeightOpReal` when `1 ≤ m`. -/
theorem isCompactOperator_diagWeightOpReal (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    IsCompactOperator (diagWeightOpReal n m) := by
  have hcomp : IsCompactOperator ((diagWeightOp n m).restrictScalars ℝ) :=
    isCompactOperator_diagWeightOp n hm
  have hsub : ∀ c ∈ lpRealSubmodule n, (diagWeightOp n m).restrictScalars ℝ c ∈ lpRealSubmodule n :=
    fun c hc a ↦ by
      simp only [ContinuousLinearMap.coe_restrictScalars', diagWeightOp_apply, sobolevWeight_neg,
        hc a, star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  have hres := hcomp.restrict hsub (isClosed_lpRealSubmodule n)
  have heq : ⇑(diagWeightOpReal n m) =
      ⇑(((diagWeightOp n m).restrictScalars ℝ).toLinearMap.restrict hsub) := funext fun _ ↦ rfl
  rwa [heq]

end RealValuedSpace

end Papers.arxiv_2401_07734
