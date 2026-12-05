module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.ChargeProperties
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.VectorMeasure.Operations
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Smirnov Decompositions of Vector Fields: Product Lifting for Charges

Coordinate splitting between $\mathbb{R}^{n+1}$ and $\mathbb{R}^n \times \mathbb{R}$, together with
the lifted $(n+1)$-dimensional divergence-free charge
$\mu^+ = (\mu \otimes (\delta_0 - \delta_\ell), -\mathrm{div}(\mu) \otimes \lambda^1|_{[0,\ell]})$
and its pairing, divergence-free, variation, and support properties from Section 4 of
`arXiv:2405.13406` (Alberto Rodríguez-Arenas and Jochen Wengenroth,
*Smirnov-decompositions of vector fields*), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_13406.piProj`, `Papers.arxiv_2405_13406.lastProj`,
  `Papers.arxiv_2405_13406.snocVec`, `Papers.arxiv_2405_13406.splitCLE`: coordinate projections
  and continuous linear equivalence $\mathbb{R}^{n+1} \simeq \mathbb{R}^n \times \mathbb{R}$.
* `Papers.arxiv_2405_13406.embedHoriz`, `Papers.arxiv_2405_13406.embedVert`: horizontal and
  vertical continuous linear embeddings into $\mathbb{R}^{n+1}$.
* `Papers.arxiv_2405_13406.liftChargeDiv`: lifted $(n+1)$-dimensional charge $\mu^+$.
* `Papers.arxiv_2405_13406.chargePair_liftChargeDiv`: action of $\mu^+$ on bounded Borel
  vector fields.
* `Papers.arxiv_2405_13406.isDivFree_liftChargeDiv`: $\mathrm{div}(\mu^+) = 0$ whenever
  $\mathrm{div}(\mu) = \sigma$.
* `Papers.arxiv_2405_13406.liftChargeDiv_base_eq`,
  `Papers.arxiv_2405_13406.liftChargeDiv_variation_base_eq`: restriction of $\mu^+$ and
  $\lvert\!\lvert\mu^+\rvert\!\rvert$ to $\mathbb{R}^n \times \{0\}$.
* `Papers.arxiv_2405_13406.liftChargeDiv_variation_strip_eq`: variation of $\mu^+$ on the open
  strip $\mathbb{R}^n \times (0, \ell)$.
* `Papers.arxiv_2405_13406.sigma_totalVariation_open_eq_zero_of_hasSignedMeasureDiv`,
  `Papers.arxiv_2405_13406.support_liftChargeDiv_subset`: vanishing of
  $\lvert\!\lvert\sigma\rvert\!\rvert$ on $\lvert\!\lvert\mu\rvert\!\rvert$-null open sets and
  support inclusion $\mathrm{supp}(\mu^+) \subseteq \mathrm{supp}(\mu) \times [0, \ell]$.

## Source correspondence

* Section 4 (`SmirnovDecomposition-arxiv.tex`, lines 1176–1336): definition of $\mu^+$,
  restriction to $\mathbb{R}^n \times \{0\}$, proof that $\mathrm{div}(\mu^+) = 0$, variation on
  the strip $S = \mathbb{R}^n \times (0, \ell)$, and support inclusion.

## Formalization Notes

None.
-/

public section

open scoped Distributions ENNReal Function InnerProductSpace MeasureTheory NNReal Topology
open MeasureTheory Set

namespace Papers.arxiv_2405_13406

/-! ### Coordinate Splitting on $\mathbb{R}^{n+1} \simeq \mathbb{R}^n \times \mathbb{R}$ -/

section CoordinateSplitting

/-- Continuous linear projection from $\mathbb{R}^{n+1}$ onto the first $n$ Euclidean
coordinates. -/
noncomputable def piProj (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (fun j : Fin n ↦ x j.castSucc)
      map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      change ∑ i : Fin n, (x i.castSucc) ^ 2 ≤
        ∑ i : Fin n, (x i.castSucc) ^ 2 + (x (Fin.last n)) ^ 2
      exact le_add_of_nonneg_right (sq_nonneg _))

theorem piProj_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    piProj n x = WithLp.toLp 2 (fun j : Fin n ↦ x j.castSucc) := by
  unfold piProj; rfl

@[simp]
theorem piProj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    piProj n x j = x j.castSucc := by
  unfold piProj; rfl

theorem norm_piProj_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖piProj n x‖ ≤ ‖x‖ := by
  have hnorm : ‖piProj n‖ ≤ 1 := by
    unfold piProj
    exact LinearMap.mkContinuous_norm_le _ zero_le_one _
  exact ((piProj n).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hnorm)

/-- Continuous linear projection extracting the $(n+1)$-th coordinate of a point in
$\mathbb{R}^{n+1}$. -/
noncomputable def lastProj (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
  coordCLM (n + 1) (Fin.last n)

theorem lastProj_def (n : ℕ) : lastProj n = coordCLM (n + 1) (Fin.last n) := by
  unfold lastProj; rfl

@[simp]
theorem lastProj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    lastProj n x = x (Fin.last n) := by
  unfold lastProj; simp

theorem abs_lastProj_le (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : |lastProj n x| ≤ ‖x‖ := by
  simpa using PiLp.norm_apply_le x (Fin.last n)

/-- Append a real coordinate $t$ to a vector $x \in \mathbb{R}^n$ to form $(x, t) \in
\mathbb{R}^{n+1}$. -/
noncomputable def snocVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t)

theorem snocVec_def (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    snocVec n x t = WithLp.toLp 2 (Fin.snoc (WithLp.ofLp x) t) := by
  unfold snocVec; rfl

@[simp]
theorem snocVec_castSucc (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (j : Fin n) :
    snocVec n x t j.castSucc = x j := by
  unfold snocVec; simp

@[simp]
theorem snocVec_last (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    snocVec n x t (Fin.last n) = t := by
  unfold snocVec; simp

@[simp]
theorem piProj_snocVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    piProj n (snocVec n x t) = x := by
  ext j; simp

theorem lastProj_snocVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    lastProj n (snocVec n x t) = t := by
  simp

theorem snocVec_piProj_lastProj (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    snocVec n (piProj n p) (lastProj n p) = p := by
  ext i; cases i using Fin.lastCases <;> simp

@[simp]
theorem snocVec_zero (n : ℕ) : snocVec n 0 0 = 0 := by
  ext i; cases i using Fin.lastCases <;> simp

@[simp]
theorem snocVec_add (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    snocVec n (x + y) (s + t) = snocVec n x s + snocVec n y t := by
  ext i; cases i using Fin.lastCases <;> simp

@[simp]
theorem snocVec_sub (n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) (s t : ℝ) :
    snocVec n (x - y) (s - t) = snocVec n x s - snocVec n y t := by
  ext i; cases i using Fin.lastCases <;> simp

@[simp]
theorem snocVec_neg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    snocVec n (-x) (-t) = -snocVec n x t := by
  ext i; cases i using Fin.lastCases <;> simp

@[simp]
theorem snocVec_smul (n : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    snocVec n (c • x) (c * t) = c • snocVec n x t := by
  ext i; cases i using Fin.lastCases <;> simp [smul_eq_mul]

theorem norm_sq_snocVec (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖snocVec n x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc, snocVec_castSucc, snocVec_last]

@[simp]
theorem norm_snocVec_zero (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ‖snocVec n v 0‖ = ‖v‖ := by
  have hsq : ‖snocVec n v 0‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_sq_snocVec]; ring
  nlinarith [norm_nonneg (snocVec n v 0), norm_nonneg v]

@[continuity, fun_prop]
theorem piProj_cont (n : ℕ) : Continuous (piProj n) := (piProj n).continuous

@[continuity, fun_prop]
theorem lastProj_cont (n : ℕ) : Continuous (lastProj n) := (lastProj n).continuous

@[continuity, fun_prop]
theorem snocVec_cont (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ snocVec n p.1 p.2) := by
  have hfun : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ snocVec n p.1 p.2) =
      WithLp.toLp 2 ∘ fun p i ↦ snocVec n p.1 p.2 i := by
    ext p i; rfl
  rw [hfun]
  refine (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin (n + 1) ↦ ℝ)).comp
    (continuous_pi fun i ↦ ?_)
  cases i using Fin.lastCases with
  | cast j =>
    simpa [Function.comp_def] using (coordCLM n j).continuous.comp
      (continuous_fst : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1)
  | last =>
    simpa using (continuous_snd : Continuous fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2)

/-- Continuous linear equivalence splitting $\mathbb{R}^{n+1} \simeq \mathbb{R}^n \times
\mathbb{R}$. -/
noncomputable def splitCLE (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ where
  toFun := fun p ↦ (piProj n p, lastProj n p)
  invFun := fun q ↦ snocVec n q.1 q.2
  left_inv := fun p ↦ snocVec_piProj_lastProj n p
  right_inv := fun q ↦ Prod.ext (piProj_snocVec n q.1 q.2) (lastProj_snocVec n q.1 q.2)
  map_add' := fun p₁ p₂ ↦ by ext <;> simp
  map_smul' := fun c p ↦ by ext <;> simp
  continuous_toFun := (piProj_cont n).prodMk (lastProj_cont n)
  continuous_invFun := snocVec_cont n

@[simp]
theorem splitCLE_apply (n : ℕ) (p : EuclideanSpace ℝ (Fin (n + 1))) :
    splitCLE n p = (piProj n p, lastProj n p) := by
  unfold splitCLE; rfl

@[simp]
theorem splitCLE_symm_apply (n : ℕ) (q : EuclideanSpace ℝ (Fin n) × ℝ) :
    (splitCLE n).symm q = snocVec n q.1 q.2 := by
  unfold splitCLE; rfl

/-- Continuous linear map embedding $\mathbb{R}^n$ into the first $n$ coordinates of
$\mathbb{R}^{n+1}$. -/
noncomputable def embedHoriz (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ snocVec n v 0
      map_add' := fun v w ↦ by simpa using snocVec_add n v w 0 0
      map_smul' := fun c v ↦ by simpa using snocVec_smul n c v 0 }
    1
    (fun v ↦ by simp)

@[simp]
theorem embedHoriz_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    embedHoriz n v = snocVec n v 0 := by
  unfold embedHoriz; rfl

theorem norm_embedHoriz (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) : ‖embedHoriz n v‖ = ‖v‖ := by
  simp

/-- Continuous linear map embedding $\mathbb{R}$ into the $(n+1)$-th coordinate of
$\mathbb{R}^{n+1}$. -/
noncomputable def embedVert (n : ℕ) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  singleCLM (n + 1) (Fin.last n)

@[simp]
theorem embedVert_apply (n : ℕ) (r : ℝ) :
    embedVert n r = r • EuclideanSpace.single (Fin.last n) (1 : ℝ) := by
  unfold embedVert; simp

theorem embedVert_eq_snocVec (n : ℕ) (r : ℝ) : embedVert n r = snocVec n 0 r := by
  ext i
  cases i using Fin.lastCases with
  | cast j => simp [(Fin.castSucc_lt_last j).ne]
  | last => simp

theorem norm_embedVert (n : ℕ) (r : ℝ) : ‖embedVert n r‖ = |r| := by
  simp [norm_smul]

end CoordinateSplitting

/-! ### Lifted Charge $\mu^+$ and Pairing Formula -/

section LiftCharge

private lemma isBounded_of_norm_le {α E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Bornology.IsBounded (Set.range f) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

private lemma integrable_of_measurable_bounded {α : Type*} [MeasurableSpace α]
    (m : Measure α) [IsFiniteMeasure m] {g : α → ℝ}
    (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) : Integrable g m := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hgb
  exact Integrable.of_bound hgm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ hC (g x) ⟨x, rfl⟩)

private lemma coord_measurable {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (j : Fin n) : Measurable (fun x ↦ φ x j) := by
  have h : (fun x ↦ φ x j) = (fun v : EuclideanSpace ℝ (Fin n) ↦ coordCLM n j v) ∘ φ := by
    ext x; simp
  rw [h]
  exact (coordCLM n j).continuous.measurable.comp hφm

private lemma coord_isBounded {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφb : Bornology.IsBounded (Set.range φ)) (j : Fin n) :
    Bornology.IsBounded (Set.range (fun x ↦ φ x j)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  exact isBounded_of_norm_le C fun x ↦ (PiLp.norm_apply_le (φ x) j).trans (hC (φ x) ⟨x, rfl⟩)

private lemma signedIntegral_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : SignedMeasure α) {f : α → β} (hf : Measurable f)
    {g : β → ℝ} (hgm : Measurable g) (hgb : Bornology.IsBounded (Set.range g)) :
    signedIntegral (s.map f) g = signedIntegral s (g ∘ f) := by
  let p := s.toJordanDecomposition.posPart
  let q := s.toJordanDecomposition.negPart
  have hdecomp : s.map f = (p.map f).toSignedMeasure - (q.map f).toSignedMeasure := by
    ext E hE
    rw [VectorMeasure.map_apply _ hf hE, sub_apply, Measure.toSignedMeasure_apply_measurable hE,
      Measure.toSignedMeasure_apply_measurable hE, measureReal_def, measureReal_def,
      Measure.map_apply hf hE, Measure.map_apply hf hE]
    exact SignedMeasure.apply_eq_posPart_real_sub_negPart_real s (hf hE)
  rw [signedIntegral_eq_sub_of_eq_sub (s.map f) (p.map f) (q.map f) hdecomp hgm hgb,
    integral_map hf.aemeasurable hgm.aestronglyMeasurable,
    integral_map hf.aemeasurable hgm.aestronglyMeasurable, signedIntegral_def]
  rfl

private noncomputable def sigmaProdSigned {n : ℕ} (ℓ : ℝ)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n))) :
    SignedMeasure (EuclideanSpace ℝ (Fin (n + 1))) :=
  ((σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))).map
      (splitCLE n).symm).toSignedMeasure -
    ((σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ))).map
      (splitCLE n).symm).toSignedMeasure

/-- The lifted $(n+1)$-dimensional charge
$\mu^+ = (\mu \otimes (\delta_0 - \delta_\ell), -\sigma \otimes \lambda^1|_{[0,\ell]})$
associated with an $n$-dimensional charge $\mu$, a finite signed measure $\sigma$, and length
$\ell$. -/
noncomputable def liftChargeDiv {n : ℕ} (ℓ : ℝ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n))) : Charge (n + 1) :=
  ((μ.mapRange (embedHoriz n).toAddMonoidHom (embedHoriz n).continuous).map
      (fun x ↦ snocVec n x 0) -
    (μ.mapRange (embedHoriz n).toAddMonoidHom (embedHoriz n).continuous).map
      (fun x ↦ snocVec n x ℓ)) -
    (sigmaProdSigned ℓ σ).mapRange (embedVert n).toAddMonoidHom (embedVert n).continuous

private lemma liftChargeDiv_apply_measurable {n : ℕ} (ℓ : ℝ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n)))
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : MeasurableSet E) :
    liftChargeDiv ℓ μ σ E =
      embedHoriz n (μ ((fun x ↦ snocVec n x 0) ⁻¹' E)) -
        embedHoriz n (μ ((fun x ↦ snocVec n x ℓ) ⁻¹' E)) -
        embedVert n (sigmaProdSigned ℓ σ E) := by
  have hm0 : Measurable (fun x ↦ snocVec n x (0 : ℝ)) :=
    (snocVec_cont n).measurable.comp (measurable_id.prodMk measurable_const)
  have hmℓ : Measurable (fun x ↦ snocVec n x ℓ) :=
    (snocVec_cont n).measurable.comp (measurable_id.prodMk measurable_const)
  unfold liftChargeDiv
  rw [sub_apply, sub_apply, VectorMeasure.map_apply _ hm0 hE, VectorMeasure.map_apply _ hmℓ hE]
  rfl

private lemma coordSignedMeasure_liftChargeDiv_castSucc {n : ℕ} (ℓ : ℝ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n))) (k : Fin n) :
    coordSignedMeasure (liftChargeDiv ℓ μ σ) k.castSucc =
      (coordSignedMeasure μ k).map (fun x ↦ snocVec n x 0) -
        (coordSignedMeasure μ k).map (fun x ↦ snocVec n x ℓ) := by
  have hm0 : Measurable (fun x ↦ snocVec n x (0 : ℝ)) :=
    (snocVec_cont n).measurable.comp (measurable_id.prodMk measurable_const)
  have hmℓ : Measurable (fun x ↦ snocVec n x ℓ) :=
    (snocVec_cont n).measurable.comp (measurable_id.prodMk measurable_const)
  ext E hE
  rw [coordSignedMeasure_apply, liftChargeDiv_apply_measurable ℓ μ σ hE,
    PiLp.sub_apply, PiLp.sub_apply, embedHoriz_apply, embedHoriz_apply,
    snocVec_castSucc, snocVec_castSucc, embedVert_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_lt_last k).ne,
    mul_zero, sub_zero, sub_apply, VectorMeasure.map_apply _ hm0 hE,
    VectorMeasure.map_apply _ hmℓ hE, coordSignedMeasure_apply, coordSignedMeasure_apply]

private lemma coordSignedMeasure_liftChargeDiv_last {n : ℕ} (ℓ : ℝ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n))) :
    coordSignedMeasure (liftChargeDiv ℓ μ σ) (Fin.last n) = -sigmaProdSigned ℓ σ := by
  ext E hE
  rw [coordSignedMeasure_apply, liftChargeDiv_apply_measurable ℓ μ σ hE,
    PiLp.sub_apply, PiLp.sub_apply, embedHoriz_apply, embedHoriz_apply,
    snocVec_last, snocVec_last, sub_self, zero_sub,
    embedVert_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ite_eq_left_iff.mpr (by simp),
    mul_one, neg_apply]

/-- Pairing of the lifted charge $\mu^+$ with any bounded Borel measurable vector field
$\varphi : \mathbb{R}^{n+1} \to \mathbb{R}^{n+1}$. -/
theorem chargePair_liftChargeDiv {n : ℕ} (ℓ : ℝ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n)))
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair (liftChargeDiv ℓ μ σ) φ =
      chargePair μ (fun x ↦ piProj n (φ (snocVec n x 0) - φ (snocVec n x ℓ))) -
        (∫ p, lastProj n (φ ((splitCLE n).symm p))
            ∂(σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))) -
          ∫ p, lastProj n (φ ((splitCLE n).symm p))
            ∂(σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ)))) := by
  have hm0 : Measurable (fun x ↦ snocVec n x (0 : ℝ)) :=
    (snocVec_cont n).measurable.comp (measurable_id.prodMk measurable_const)
  have hmℓ : Measurable (fun x ↦ snocVec n x ℓ) :=
    (snocVec_cont n).measurable.comp (measurable_id.prodMk measurable_const)
  have hcast : ∀ k : Fin n,
      signedIntegral (coordSignedMeasure (liftChargeDiv ℓ μ σ) k.castSucc)
          (fun y ↦ φ y k.castSucc) =
        signedIntegral (coordSignedMeasure μ k)
          (fun x ↦ piProj n (φ (snocVec n x 0) - φ (snocVec n x ℓ)) k) := fun k ↦ by
    have hgm := coord_measurable hφm k.castSucc
    have hgb := coord_isBounded hφb k.castSucc
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hgb
    rw [coordSignedMeasure_liftChargeDiv_castSucc ℓ μ σ k, signedIntegral_sub_left _ _ hgm hgb,
      signedIntegral_map _ hm0 hgm hgb, signedIntegral_map _ hmℓ hgm hgb,
      ← signedIntegral_sub_right _ (hgm.comp hm0)
        (isBounded_of_norm_le C fun x ↦ hC _ ⟨_, rfl⟩)
        (hgm.comp hmℓ) (isBounded_of_norm_le C fun x ↦ hC _ ⟨_, rfl⟩)]
    refine signedIntegral_congr _ fun x ↦ ?_
    simp [Function.comp_apply]
  have hlast :
      signedIntegral (coordSignedMeasure (liftChargeDiv ℓ μ σ) (Fin.last n))
          (fun y ↦ φ y (Fin.last n)) =
        -(∫ p, lastProj n (φ ((splitCLE n).symm p))
            ∂(σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))) -
          ∫ p, lastProj n (φ ((splitCLE n).symm p))
            ∂(σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ)))) := by
    have hgm := coord_measurable hφm (Fin.last n)
    have hgb := coord_isBounded hφb (Fin.last n)
    have hsymm_m : Measurable ((splitCLE n).symm :
        EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin (n + 1))) :=
      (splitCLE n).symm.continuous.measurable
    rw [coordSignedMeasure_liftChargeDiv_last ℓ μ σ, signedIntegral_neg_left,
      signedIntegral_eq_sub_of_eq_sub (sigmaProdSigned ℓ σ) _ _ rfl hgm hgb,
      integral_map hsymm_m.aemeasurable hgm.aestronglyMeasurable,
      integral_map hsymm_m.aemeasurable hgm.aestronglyMeasurable]
    simp only [lastProj_apply]
  rw [chargePair_def, Fin.sum_univ_castSucc]
  simp_rw [hcast]
  rw [hlast, ← chargePair_def]
  ring

end LiftCharge

/-! ### Divergence-Free Property of $\mu^+$ -/

section DivFree

private lemma snocVec_eq_add (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    snocVec n x t = embedHoriz n x + embedVert n t := by
  ext i
  cases i using Fin.lastCases with
  | cast k => simp [(Fin.castSucc_lt_last k).ne]
  | last => simp

private noncomputable def sliceTest {n : ℕ} (ψ : 𝓓(RnOpen (n + 1), ℝ)) (t : ℝ) :
    𝓓(RnOpen n, ℝ) where
  toFun := fun y ↦ ψ (snocVec n y t)
  contDiff' := by
    have hline : ∀ y, snocVec n y t = embedHoriz n y + embedVert n t :=
      fun y ↦ snocVec_eq_add n y t
    simp_rw [hline]
    exact ψ.contDiff.comp ((embedHoriz n).contDiff.add contDiff_const)
  hasCompactSupport' := by
    have hcont : Continuous (fun y ↦ snocVec n y t) :=
      (snocVec_cont n).comp (continuous_id.prodMk continuous_const)
    have hsub : tsupport (fun y ↦ ψ (snocVec n y t)) ⊆ piProj n '' tsupport ψ := by
      have hsupp : Function.support (fun y ↦ ψ (snocVec n y t)) ⊆
          (fun y ↦ snocVec n y t) ⁻¹' tsupport ψ := fun y hy ↦
        subset_tsupport ψ (by simpa using hy)
      have hts : tsupport (fun y ↦ ψ (snocVec n y t)) ⊆
          (fun y ↦ snocVec n y t) ⁻¹' tsupport ψ :=
        closure_minimal hsupp (isClosed_closure.preimage hcont)
      intro y hy
      exact ⟨snocVec n y t, hts hy, piProj_snocVec n y t⟩
    exact (ψ.hasCompactSupport.image (piProj_cont n)).of_isClosed_subset isClosed_closure hsub
  tsupport_subset' := by simp

private lemma piProj_euclidGradient {n : ℕ} (ψ : 𝓓(RnOpen (n + 1), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    piProj n (euclidGradient ψ (snocVec n x t)) = euclidGradient (sliceTest ψ t) x := by
  ext j
  simp only [piProj_apply, euclidGradient_apply]
  have hline : (fun y ↦ snocVec n y t) = fun y ↦ embedHoriz n y + embedVert n t :=
    funext fun y ↦ snocVec_eq_add n y t
  have hdiff_line : HasFDerivAt (fun y ↦ snocVec n y t) (embedHoriz n) x := by
    rw [hline]; exact (embedHoriz n).hasFDerivAt.add_const (embedVert n t)
  have hdiff_ψ := (ψ.contDiff.differentiable (by simp) (snocVec n x t)).hasFDerivAt
  have hcomp := hdiff_ψ.comp x hdiff_line
  have hslice_eq : (sliceTest ψ t : EuclideanSpace ℝ (Fin n) → ℝ) =
      (ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) ∘ (fun y ↦ snocVec n y t) := rfl
  rw [hslice_eq, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  ext i
  cases i using Fin.lastCases with
  | cast k => simp [PiLp.single_apply, Fin.castSucc_inj]
  | last => simp [(Fin.castSucc_lt_last j).ne.symm]

private lemma hasDerivAt_slice_vert {n : ℕ} (ψ : 𝓓(RnOpen (n + 1), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ ψ (snocVec n x s)) (lastProj n (euclidGradient ψ (snocVec n x t))) t := by
  have hline : ∀ s, snocVec n x s = embedHoriz n x + embedVert n s :=
    fun s ↦ snocVec_eq_add n x s
  have hdiff_line : HasDerivAt (fun s ↦ snocVec n x s) (embedVert n 1) t := by
    simp_rw [hline]
    exact ((embedVert n).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)).const_add
      (embedHoriz n x)
  have hcomp := (ψ.contDiff.differentiable (by simp) (snocVec n x t)).hasFDerivAt.comp_hasDerivAt
    t hdiff_line
  rw [lastProj_apply, euclidGradient_apply,
    ← one_smul ℝ (EuclideanSpace.single (Fin.last n) (1 : ℝ)), ← embedVert_apply]
  exact hcomp

private lemma continuous_euclidGradient {n : ℕ} (ψ : 𝓓(RnOpen n, ℝ)) :
    Continuous (euclidGradient ψ) := by
  have hgrad_eq : euclidGradient ψ = WithLp.toLp 2 ∘ fun x j ↦
      fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j (1 : ℝ)) := by
    ext x j; simp
  rw [hgrad_eq]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun j ↦ (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const)

private lemma hasCompactSupport_euclidGradient {n : ℕ} (ψ : 𝓓(RnOpen n, ℝ)) :
    HasCompactSupport (euclidGradient ψ) := by
  refine ψ.hasCompactSupport.mono' fun x hx ↦ ?_
  by_contra hxψ
  exact hx (by
    ext j; simp only [euclidGradient_apply, PiLp.zero_apply]
    rw [(notMem_tsupport_iff_eventuallyEq.mp hxψ).fderiv_eq]; simp)

/-- If $\mathrm{div}(\mu) = \sigma$ for a finite signed measure $\sigma$, then the lifted
$(n+1)$-dimensional charge $\mu^+$ is divergence-free ($\mathrm{div}(\mu^+) = 0$). -/
theorem isDivFree_liftChargeDiv {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) {μ : Charge n}
    {σ : SignedMeasure (EuclideanSpace ℝ (Fin n))} (hdiv : HasSignedMeasureDiv μ σ) :
    IsDivFree (liftChargeDiv ℓ μ σ) := by
  rw [isDivFree_iff]
  intro ψ
  have hgrad_cont := continuous_euclidGradient ψ
  obtain ⟨Cgrad, hCgrad⟩ := hgrad_cont.bounded_above_of_compact_support
    (hasCompactSupport_euclidGradient ψ)
  rw [chargePair_liftChargeDiv ℓ μ σ hgrad_cont.measurable (isBounded_of_norm_le Cgrad hCgrad)]
  let g₀ := euclidGradient (sliceTest ψ 0)
  let gℓ := euclidGradient (sliceTest ψ ℓ)
  obtain ⟨C₀, hC₀⟩ := (continuous_euclidGradient (sliceTest ψ 0)).bounded_above_of_compact_support
    (hasCompactSupport_euclidGradient (sliceTest ψ 0))
  obtain ⟨Cℓ, hCℓ⟩ := (continuous_euclidGradient (sliceTest ψ ℓ)).bounded_above_of_compact_support
    (hasCompactSupport_euclidGradient (sliceTest ψ ℓ))
  have hhoriz : chargePair μ (fun x ↦ piProj n (euclidGradient ψ (snocVec n x 0) -
        euclidGradient ψ (snocVec n x ℓ))) =
      signedIntegral σ (sliceTest ψ ℓ) - signedIntegral σ (sliceTest ψ 0) := by
    have hfun : (fun x ↦ piProj n (euclidGradient ψ (snocVec n x 0) -
          euclidGradient ψ (snocVec n x ℓ))) = fun x ↦ g₀ x - gℓ x := by
      ext x j
      rw [map_sub, PiLp.sub_apply, PiLp.sub_apply, piProj_euclidGradient, piProj_euclidGradient]
    rw [hfun, chargePair_sub_right μ (continuous_euclidGradient _).measurable
      (isBounded_of_norm_le C₀ hC₀) (continuous_euclidGradient _).measurable
      (isBounded_of_norm_le Cℓ hCℓ)]
    linarith [(hasSignedMeasureDiv_iff _ _).mp hdiv (sliceTest ψ 0),
      (hasSignedMeasureDiv_iff _ _).mp hdiv (sliceTest ψ ℓ)]
  let F : EuclideanSpace ℝ (Fin n) × ℝ → ℝ :=
    fun p ↦ lastProj n (euclidGradient ψ ((splitCLE n).symm p))
  have hF_cont : Continuous F :=
    (lastProj_cont n).comp (hgrad_cont.comp (splitCLE n).symm.continuous)
  have hF_int : ∀ m : Measure (EuclideanSpace ℝ (Fin n)), [IsFiniteMeasure m] →
      ∫ p, F p ∂(m.prod (volume.restrict (Icc 0 ℓ))) =
        ∫ x, (sliceTest ψ ℓ x - sliceTest ψ 0 x) ∂m := fun m _ ↦ by
    have hint : Integrable F (m.prod (volume.restrict (Icc 0 ℓ))) :=
      Integrable.of_bound hF_cont.measurable.aestronglyMeasurable Cgrad
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_eq_abs]; exact (abs_lastProj_le n _).trans (hCgrad _))
    rw [integral_prod F hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hslice_cont : Continuous (fun s ↦ lastProj n (euclidGradient ψ (snocVec n x s))) :=
      (lastProj_cont n).comp (hgrad_cont.comp ((snocVec_cont n).comp
        (continuous_const.prodMk continuous_id)))
    have hftc : ∫ s in (0 : ℝ)..ℓ, lastProj n (euclidGradient ψ (snocVec n x s)) =
        ψ (snocVec n x ℓ) - ψ (snocVec n x 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ hasDerivAt_slice_vert ψ x s) (hslice_cont.intervalIntegrable 0 ℓ)
    have hset : ∫ s : ℝ, F (x, s) ∂(volume.restrict (Icc 0 ℓ)) =
        ∫ s in (0 : ℝ)..ℓ, lastProj n (euclidGradient ψ (snocVec n x s)) := by
      dsimp only [F]
      simp only [splitCLE_symm_apply]
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hℓ.le]
    dsimp only
    rw [hset, hftc]
    rfl
  obtain ⟨D₀, hD₀⟩ := (sliceTest ψ 0).continuous.bounded_above_of_compact_support
    (sliceTest ψ 0).hasCompactSupport
  obtain ⟨Dℓ, hDℓ⟩ := (sliceTest ψ ℓ).continuous.bounded_above_of_compact_support
    (sliceTest ψ ℓ).hasCompactSupport
  have hvert :
      ∫ p₀, F p₀ ∂(σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))) -
        ∫ p₀, F p₀ ∂(σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ))) =
      signedIntegral σ (sliceTest ψ ℓ) - signedIntegral σ (sliceTest ψ 0) := by
    rw [hF_int _, hF_int _,
      ← signedIntegral_sub_right σ (sliceTest ψ ℓ).continuous.measurable
        (isBounded_of_norm_le Dℓ hDℓ) (sliceTest ψ 0).continuous.measurable
        (isBounded_of_norm_le D₀ hD₀), signedIntegral_def]
  rw [hhoriz]
  change (signedIntegral σ (sliceTest ψ ℓ) - signedIntegral σ (sliceTest ψ 0)) -
    (∫ p₀, F p₀ ∂(σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))) -
      ∫ p₀, F p₀ ∂(σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ)))) = 0
  rw [hvert, sub_self]

end DivFree

/-! ### Base Restriction, Strip Variation, and Support Properties -/

section BaseStripAndSupport

private lemma measurableEmbedding_snocVec {n : ℕ} (t : ℝ) :
    MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ snocVec n x t) := by
  refine ⟨fun x y hxy ↦ by simpa using congrArg (piProj n) hxy,
    (snocVec_cont n).measurable.comp (measurable_id.prodMk measurable_const), fun {A} hA ↦ ?_⟩
  have himg : (fun x : EuclideanSpace ℝ (Fin n) ↦ snocVec n x t) '' A =
      splitCLE n ⁻¹' (A ×ˢ {t}) := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage, splitCLE_apply, Set.mem_prod,
      Set.mem_singleton_iff]
    refine ⟨?_, fun ⟨hx, ht⟩ ↦ ⟨piProj n p, hx, by rw [← ht, snocVec_piProj_lastProj]⟩⟩
    rintro ⟨x, hx, rfl⟩
    simp [hx]
  rw [himg]
  exact (splitCLE n).continuous.measurable (hA.prod (measurableSet_singleton t))

private lemma variation_mapRange_embedHoriz {n : ℕ} (μ : Charge n) :
    (μ.mapRange (embedHoriz n).toAddMonoidHom (embedHoriz n).continuous).variation =
      μ.variation := by
  refine le_antisymm
    (VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_)
    (VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_)
  · change ‖embedHoriz n (μ E)‖ₑ ≤ μ.variation E
    rw [← ofReal_norm, norm_embedHoriz, ofReal_norm]
    exact VectorMeasure.eNorm_measure_le_variation μ E
  · have hnorm : ‖μ E‖ₑ =
        ‖(μ.mapRange (embedHoriz n).toAddMonoidHom (embedHoriz n).continuous) E‖ₑ := by
      change ‖μ E‖ₑ = ‖embedHoriz n (μ E)‖ₑ
      rw [← ofReal_norm (μ E), ← ofReal_norm (embedHoriz n (μ E)), norm_embedHoriz]
    rw [hnorm]
    exact VectorMeasure.eNorm_measure_le_variation _ E

private lemma variation_mapRange_embedVert {n : ℕ}
    (s : SignedMeasure (EuclideanSpace ℝ (Fin (n + 1)))) :
    (s.mapRange (embedVert n).toAddMonoidHom (embedVert n).continuous).variation = s.variation := by
  refine le_antisymm
    (VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_)
    (VectorMeasure.variation_le_of_forall_eNorm_le fun E _ ↦ ?_)
  · change ‖embedVert n (s E)‖ₑ ≤ s.variation E
    rw [← ofReal_norm, norm_embedVert, ← Real.norm_eq_abs, ofReal_norm]
    exact VectorMeasure.eNorm_measure_le_variation s E
  · have hnorm : ‖s E‖ₑ =
        ‖(s.mapRange (embedVert n).toAddMonoidHom (embedVert n).continuous) E‖ₑ := by
      change ‖s E‖ₑ = ‖embedVert n (s E)‖ₑ
      rw [← ofReal_norm (s E), ← ofReal_norm (embedVert n (s E)), norm_embedVert,
        ← Real.norm_eq_abs]
    rw [hnorm]
    exact VectorMeasure.eNorm_measure_le_variation _ E

/-- Restriction of the lifted charge $\mu^+$ to the base hyperplane $\mathbb{R}^n \times \{0\}$
recovers $\mu$: $\mu^+(A \times \{0\}) = (\mu(A), 0)$ for every Borel set $A \subseteq
\mathbb{R}^n$. -/
theorem liftChargeDiv_base_eq {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n)))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    liftChargeDiv ℓ μ σ (splitCLE n ⁻¹' (A ×ˢ {0})) = snocVec n (μ A) 0 := by
  let A₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (A ×ˢ {0})
  have hA₀ : MeasurableSet A₀ :=
    (splitCLE n).continuous.measurable (hA.prod (measurableSet_singleton 0))
  have hpre0 : (fun x ↦ snocVec n x (0 : ℝ)) ⁻¹' A₀ = A := by ext x; simp [A₀]
  have hpreℓ : (fun x ↦ snocVec n x ℓ) ⁻¹' A₀ = ∅ := by ext x; simp [A₀, hℓ.ne']
  have hprod_zero : ∀ m : Measure (EuclideanSpace ℝ (Fin n)), [IsFiniteMeasure m] →
      ((m.prod (volume.restrict (Icc 0 ℓ))).map (splitCLE n).symm) A₀ = 0 := fun m _ ↦ by
    have hpre : (splitCLE n).symm ⁻¹' A₀ = A ×ˢ {0} := by ext p; simp [A₀]
    rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hA₀, hpre, Measure.prod_prod,
      Measure.restrict_apply (measurableSet_singleton 0),
      measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
  rw [liftChargeDiv_apply_measurable ℓ μ σ hA₀, hpre0, hpreℓ, μ.empty, map_zero, sub_zero]
  have hσ0 : sigmaProdSigned ℓ σ A₀ = 0 := by
    simp only [sigmaProdSigned, sub_apply, Measure.toSignedMeasure_apply_measurable hA₀,
      measureReal_def, hprod_zero, ENNReal.toReal_zero, sub_self]
  rw [hσ0, map_zero, sub_zero, embedHoriz_apply]

/-- Projecting the base restriction of $\mu^+$ onto the first $n$ coordinates yields $\mu(A)$. -/
theorem piProj_liftChargeDiv_base_eq {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n)))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    piProj n (liftChargeDiv ℓ μ σ (splitCLE n ⁻¹' (A ×ˢ {0}))) = μ A := by
  rw [liftChargeDiv_base_eq hℓ μ σ hA, piProj_snocVec]

/-- Variation of $\mu^+$ on the base slice $A \times \{0\}$ equals
$\lvert\!\lvert\mu\rvert\!\rvert(A)$ for every Borel set $A \subseteq \mathbb{R}^n$. -/
theorem liftChargeDiv_variation_base_eq {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n)))
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : MeasurableSet A) :
    (liftChargeDiv ℓ μ σ).variation (splitCLE n ⁻¹' (A ×ˢ {0})) = μ.variation A := by
  let H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (univ ×ˢ {0})
  have hH₀ : MeasurableSet H₀ :=
    (splitCLE n).continuous.measurable (MeasurableSet.univ.prod (measurableSet_singleton 0))
  let f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) := fun x ↦ snocVec n x 0
  have hf₀_emb := measurableEmbedding_snocVec (n := n) 0
  have hrest : (liftChargeDiv ℓ μ σ).restrict H₀ =
      (μ.mapRange (embedHoriz n).toAddMonoidHom (embedHoriz n).continuous).map f₀ := by
    ext E hE
    rw [VectorMeasure.restrict_apply _ hH₀ hE, VectorMeasure.map_apply _ hf₀_emb.measurable hE]
    have hE_eq : E ∩ H₀ = splitCLE n ⁻¹' ((f₀ ⁻¹' E) ×ˢ {0}) := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, splitCLE_apply, Set.mem_prod,
        Set.mem_univ, Set.mem_singleton_iff, true_and, H₀, f₀]
      refine ⟨fun ⟨hpE, hp0⟩ ↦ ⟨?_, hp0⟩, fun ⟨hpE, hp0⟩ ↦ ⟨?_, hp0⟩⟩
      · have hp_eq : snocVec n (piProj n p) 0 = p := by
          rw [← hp0, snocVec_piProj_lastProj]
        rwa [hp_eq]
      · have hp_eq : snocVec n (piProj n p) 0 = p := by
          rw [← hp0, snocVec_piProj_lastProj]
        rwa [← hp_eq]
    rw [hE_eq, liftChargeDiv_base_eq hℓ μ σ (hf₀_emb.measurable hE)]
    rfl
  have hvar_eq : (liftChargeDiv ℓ μ σ).variation.restrict H₀ = μ.variation.map f₀ := by
    rw [← VectorMeasure.variation_restrict hH₀, hrest, hf₀_emb.variation_map,
      variation_mapRange_embedHoriz]
  have hsub : splitCLE n ⁻¹' (A ×ˢ {0}) ⊆ H₀ :=
    Set.preimage_mono (Set.prod_mono_left (Set.subset_univ A))
  have hA₀ : MeasurableSet (splitCLE n ⁻¹' (A ×ˢ {0})) :=
    (splitCLE n).continuous.measurable (hA.prod (measurableSet_singleton 0))
  rw [← Measure.restrict_eq_self _ hsub, hvar_eq, Measure.map_apply hf₀_emb.measurable hA₀]
  congr 1; ext x; simp

/-- Variation of $\mu^+$ on any Borel subset $E$ of the open strip
$S = \mathbb{R}^n \times (0, \ell)$ equals $(\lvert\!\lvert\sigma\rvert\!\rvert \otimes
\lambda^1|_{(0,\ell)})(E)$. -/
theorem liftChargeDiv_variation_strip_eq {n : ℕ} (ℓ : ℝ) (μ : Charge n)
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n)))
    {E : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hE : MeasurableSet E)
    (hES : E ⊆ splitCLE n ⁻¹' (univ ×ˢ Ioo 0 ℓ)) :
    (liftChargeDiv ℓ μ σ).variation E =
      (σ.totalVariation.prod (volume.restrict (Ioo 0 ℓ))).map (splitCLE n).symm E := by
  let S : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (univ ×ˢ Ioo 0 ℓ)
  have hS : MeasurableSet S :=
    (splitCLE n).continuous.measurable (MeasurableSet.univ.prod measurableSet_Ioo)
  have hrest : (liftChargeDiv ℓ μ σ).restrict S =
      ((-sigmaProdSigned ℓ σ).restrict S).mapRange (embedVert n).toAddMonoidHom
        (embedVert n).continuous := by
    refine VectorMeasure.ext fun A hA ↦ ?_
    have hpre0 : (fun x ↦ snocVec n x (0 : ℝ)) ⁻¹' (A ∩ S) = ∅ := by
      ext x; simp [S, Set.mem_Ioo]
    have hpreℓ : (fun x ↦ snocVec n x ℓ) ⁻¹' (A ∩ S) = ∅ := by
      ext x; simp [S, Set.mem_Ioo]
    rw [VectorMeasure.restrict_apply _ hS hA, liftChargeDiv_apply_measurable ℓ μ σ (hA.inter hS),
      hpre0, hpreℓ, μ.empty, map_zero, sub_self, zero_sub]
    change -embedVert n (sigmaProdSigned ℓ σ (A ∩ S)) =
      embedVert n ((-sigmaProdSigned ℓ σ).restrict S A)
    rw [VectorMeasure.restrict_apply _ hS hA, neg_apply, map_neg]
  have hvar_eq : (liftChargeDiv ℓ μ σ).variation.restrict S =
      (sigmaProdSigned ℓ σ).totalVariation.restrict S := by
    rw [← VectorMeasure.variation_restrict hS, hrest, variation_mapRange_embedVert,
      VectorMeasure.variation_restrict hS, VectorMeasure.variation_neg,
      SignedMeasure.totalVariation_eq_variation]
  let m₁ := (σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))).map (splitCLE n).symm
  let m₂ := (σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ))).map (splitCLE n).symm
  have hm_sing : m₁ ⟂ₘ m₂ := by
    obtain ⟨P, hPm, hPpos, hPneg⟩ := σ.toJordanDecomposition.mutuallySingular
    let Q : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (P ×ˢ univ)
    have hQm : MeasurableSet Q := (splitCLE n).continuous.measurable (hPm.prod MeasurableSet.univ)
    refine ⟨Q, hQm, ?_, ?_⟩
    · have hpre : (splitCLE n).symm ⁻¹' Q = P ×ˢ univ := by ext q; simp [Q]
      rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hQm, hpre, Measure.prod_prod,
        hPpos, zero_mul]
    · have hpre : (splitCLE n).symm ⁻¹' Qᶜ = Pᶜ ×ˢ univ := by ext q; simp [Q]
      rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hQm.compl, hpre,
        Measure.prod_prod, hPneg, zero_mul]
  have htv_eq : (sigmaProdSigned ℓ σ).totalVariation = m₁ + m₂ := by
    have hjd : (sigmaProdSigned ℓ σ).toJordanDecomposition =
        { posPart := m₁, negPart := m₂, mutuallySingular := hm_sing } :=
      SignedMeasure.toJordanDecomposition_eq rfl
    rw [SignedMeasure.totalVariation, hjd]
  have hadd_prod : (σ.toJordanDecomposition.posPart + σ.toJordanDecomposition.negPart).prod
        (volume.restrict (Ioo 0 ℓ)) =
      σ.toJordanDecomposition.posPart.prod (volume.restrict (Ioo 0 ℓ)) +
        σ.toJordanDecomposition.negPart.prod (volume.restrict (Ioo 0 ℓ)) := by
    refine Measure.ext_prod fun {s t} hs ht ↦ ?_
    simp [Measure.prod_prod, add_mul]
  have hIoo_restrict : (volume.restrict (Icc (0 : ℝ) ℓ)).restrict (Ioo 0 ℓ) =
      volume.restrict (Ioo 0 ℓ) := by
    rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self]
  have hm_eq : ∀ (m : Measure (EuclideanSpace ℝ (Fin n))), [IsFiniteMeasure m] →
      ((m.prod (volume.restrict (Icc 0 ℓ))).map (splitCLE n).symm) E =
        ((m.prod (volume.restrict (Ioo 0 ℓ))).map (splitCLE n).symm) E := fun m _ ↦ by
    have hsub_pre : (splitCLE n).symm ⁻¹' E ⊆ univ ×ˢ Ioo 0 ℓ := fun q hq ↦ by
      simpa [S] using hES hq
    rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hE,
      Measure.map_apply (splitCLE n).symm.continuous.measurable hE,
      ← Measure.restrict_eq_self _ hsub_pre, ← Measure.prod_restrict, Measure.restrict_univ,
      hIoo_restrict]
  calc (liftChargeDiv ℓ μ σ).variation E
    _ = ((liftChargeDiv ℓ μ σ).variation.restrict S) E := (Measure.restrict_eq_self _ hES).symm
    _ = (sigmaProdSigned ℓ σ).totalVariation.restrict S E := by rw [hvar_eq]
    _ = (sigmaProdSigned ℓ σ).totalVariation E := Measure.restrict_eq_self _ hES
    _ = m₁ E + m₂ E := by rw [htv_eq, add_apply]
    _ = ((σ.toJordanDecomposition.posPart.prod (volume.restrict (Ioo 0 ℓ))).map
          (splitCLE n).symm) E +
        ((σ.toJordanDecomposition.negPart.prod (volume.restrict (Ioo 0 ℓ))).map
          (splitCLE n).symm) E := by rw [hm_eq _, hm_eq _]
    _ = (σ.totalVariation.prod (volume.restrict (Ioo 0 ℓ))).map (splitCLE n).symm E := by
      rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hE,
        Measure.map_apply (splitCLE n).symm.continuous.measurable hE,
        Measure.map_apply (splitCLE n).symm.continuous.measurable hE,
        SignedMeasure.totalVariation, hadd_prod, add_apply]

private lemma exists_smooth_bump_on_compact {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ χ : 𝓓(RnOpen n, ℝ),
      tsupport χ ⊆ U ∧ (∀ x, 0 ≤ χ x) ∧ (∀ x, χ x ≤ 1) ∧ (∀ x ∈ K, χ x = 1) := by
  have hball : ∀ x : EuclideanSpace ℝ (Fin n),
      ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.closedBall x (2 * r) ⊆ U) := fun x ↦ by
    by_cases hx : x ∈ K
    · obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU x (hKU hx)
      exact ⟨δ / 3, by linarith, fun _ ↦ (Metric.closedBall_subset_ball (by linarith)).trans hδU⟩
    · exact ⟨1, zero_lt_one, fun h' ↦ False.elim (hx h')⟩
  choose r hr_pos hr_sub using hball
  classical
  obtain ⟨I, hIK, hI_cov⟩ := hK.elim_nhds_subcover
    (fun x ↦ Metric.ball x (r x)) (fun x _ ↦ Metric.ball_mem_nhds x (hr_pos x))
  let bc : ∀ x : EuclideanSpace ℝ (Fin n), ContDiffBump x := fun x ↦
    ⟨r x, 2 * r x, hr_pos x, by linarith [hr_pos x]⟩
  let χFun : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ 1 - ∏ x ∈ I, (1 - (bc x) y)
  have hsupp_sub : Function.support χFun ⊆ ⋃ x ∈ I, Metric.closedBall x (2 * r x) := fun y hy ↦ by
    by_contra hyB
    have hprod1 : ∏ x ∈ I, (1 - (bc x) y) = 1 := by
      refine Finset.prod_eq_one fun x hxI ↦ ?_
      have hdist : 2 * r x ≤ dist y x := by
        by_contra hlt; push Not at hlt
        exact hyB (Set.mem_iUnion₂.mpr ⟨x, hxI, Metric.mem_closedBall.mpr (le_of_lt hlt)⟩)
      simp [(bc x).zero_of_le_dist hdist]
    exact hy (by simp [χFun, hprod1])
  have htsupp_B : tsupport χFun ⊆ ⋃ x ∈ I, Metric.closedBall x (2 * r x) :=
    (I.finite_toSet.isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall).closure_subset_iff.mpr
      hsupp_sub
  refine ⟨⟨χFun, contDiff_const.sub (contDiff_prod fun x _ ↦ contDiff_const.sub (bc x).contDiff),
    (I.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _).of_isClosed_subset
      isClosed_closure htsupp_B, by simp⟩,
    htsupp_B.trans (Set.iUnion₂_subset fun x hxI ↦ hr_sub x (hIK x hxI)),
    fun y ↦ sub_nonneg.mpr (Finset.prod_le_one₀ (fun x _ ↦ sub_nonneg.mpr (bc x).le_one)
      fun x _ ↦ sub_le_self 1 (bc x).nonneg),
    fun y ↦ sub_le_self _ (Finset.prod_nonneg fun x _ ↦ sub_nonneg.mpr (bc x).le_one),
    fun y hy ↦ ?_⟩
  obtain ⟨x₀, hx₀I, hy_ball⟩ := Set.mem_iUnion₂.mp (hI_cov hy)
  have hb1 : (bc x₀) y = 1 :=
    (bc x₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hy_ball)
  change 1 - ∏ x ∈ I, (1 - (bc x) y) = 1
  rw [Finset.prod_eq_zero hx₀I (by simp [hb1]), sub_zero]

private lemma posPart_open_eq_zero_of_signedIntegral_eq_zero {n : ℕ}
    (σ : SignedMeasure (EuclideanSpace ℝ (Fin n)))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (hvanish : ∀ ψ : 𝓓(RnOpen n, ℝ), tsupport ψ ⊆ U → signedIntegral σ ψ = 0) :
    σ.toJordanDecomposition.posPart U = 0 := by
  by_contra hpos
  let p := σ.toJordanDecomposition.posPart
  let q := σ.toJordanDecomposition.negPart
  obtain ⟨P, hPm, hPq, hPp⟩ := σ.toJordanDecomposition.mutuallySingular.symm
  have hpU_eq : p (U ∩ P) = p U := by
    have hpart : p U = p (U ∩ P) + p (U ∩ Pᶜ) := by
      rw [← measure_union (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (hU.measurableSet.inter hPm.compl), ← Set.inter_union_distrib_left, Set.union_compl_self,
        Set.inter_univ]
    rw [hpart, measure_mono_null Set.inter_subset_right hPp, add_zero]
  have hpUP_pos : 0 < p.real (U ∩ P) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨by rw [hpU_eq]; exact pos_iff_ne_zero.mpr hpos, measure_lt_top p (U ∩ P)⟩
  let δ : ℝ := p.real (U ∩ P) / 2
  have hδ : 0 < δ := half_pos hpUP_pos
  obtain ⟨K, hK_sub, hK_comp, hK_lt⟩ := (hU.measurableSet.inter hPm).exists_isCompact_lt_add
    (measure_ne_top p (U ∩ P))
    (by simp [ENNReal.ofReal_eq_zero, not_le.mpr hδ] : ENNReal.ofReal δ ≠ 0)
  have hpK_pos : 0 < p.real K := by
    have hle : p.real (U ∩ P) ≤ p.real K + δ := by
      rw [measureReal_def, measureReal_def, ← ENNReal.toReal_ofReal hδ.le,
        ← ENNReal.toReal_add (measure_ne_top p K) ENNReal.ofReal_ne_top]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top p K, ENNReal.ofReal_ne_top⟩)
        hK_lt.le
    linarith [show δ = p.real (U ∩ P) / 2 from rfl]
  let V : ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun m ↦ ⋃ y ∈ K, Metric.ball y (1 / ((m : ℝ) + 1))
  have hV_open : ∀ m, IsOpen (V m) := fun m ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hKV : ∀ m, K ⊆ V m := fun m x hx ↦
    Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (by positivity)⟩
  have hInter_eq : (⋂ m : ℕ, V m) = K := by
    refine subset_antisymm (fun x hx ↦ ?_) (Set.subset_iInter hKV)
    have hx_clos : x ∈ closure K := Metric.mem_closure_iff.mpr fun r hr ↦ by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
      obtain ⟨y, hyK, hy⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp hx m)
      exact ⟨y, hyK, lt_trans hy hm⟩
    exact hK_comp.isClosed.closure_eq ▸ hx_clos
  have htend_q : Filter.Tendsto (fun m ↦ q (V m)) Filter.atTop (𝓝 0) := by
    rw [← measure_mono_null (hK_sub.trans Set.inter_subset_right) hPq, ← hInter_eq]
    refine tendsto_measure_iInter_atTop (fun m ↦ (hV_open m).measurableSet.nullMeasurableSet)
      (fun a b hij x hx ↦ ?_) ⟨0, measure_ne_top q (V 0)⟩
    obtain ⟨y, hyK, hy⟩ := Set.mem_iUnion₂.mp hx
    have hdiv : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) := by gcongr
    exact Set.mem_iUnion₂.mpr ⟨y, hyK, lt_of_lt_of_le hy hdiv⟩
  have htend_q_real : Filter.Tendsto (fun m ↦ q.real (V m)) Filter.atTop (𝓝 0) := by
    change Filter.Tendsto (ENNReal.toReal ∘ fun m ↦ q (V m)) Filter.atTop (𝓝 0)
    simpa using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend_q
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (htend_q_real.eventually (Iio_mem_nhds (half_pos hpK_pos)))
  have hqVm_lt : q.real (V m) < p.real K / 2 := hm m le_rfl
  let W : Set (EuclideanSpace ℝ (Fin n)) := U ∩ V m
  obtain ⟨χ, hχ_supp, hχ_nonneg, hχ_le_one, hχ_one⟩ :=
    exists_smooth_bump_on_compact (hU.inter (hV_open m)) hK_comp
      (Set.subset_inter (hK_sub.trans Set.inter_subset_left) (hKV m))
  have hχ_bd : Bornology.IsBounded (Set.range (χ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
    isBounded_of_norm_le 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ_nonneg x)]; exact hχ_le_one x
  have hχ_p : p.real K ≤ ∫ x, χ x ∂p := by
    calc p.real K = ∫ _ in K, (1 : ℝ) ∂p := by simp [smul_eq_mul]
      _ = ∫ x in K, χ x ∂p :=
        setIntegral_congr_fun hK_comp.measurableSet fun x hx ↦ (hχ_one x hx).symm
      _ ≤ ∫ x, χ x ∂p := setIntegral_le_integral
        (integrable_of_measurable_bounded p χ.continuous.measurable hχ_bd)
        (Filter.Eventually.of_forall hχ_nonneg)
  have hχ_q : ∫ x, χ x ∂q ≤ q.real (V m) := by
    calc ∫ x, χ x ∂q = ∫ x in W, χ x ∂q :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
            image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hχ_supp hmem)).symm
      _ ≤ ∫ _ in W, (1 : ℝ) ∂q := setIntegral_mono_on
          (integrable_of_measurable_bounded q χ.continuous.measurable hχ_bd).integrableOn
          (integrableOn_const (measure_ne_top q W)) (hU.inter (hV_open m)).measurableSet
          fun x _ ↦ hχ_le_one x
      _ = q.real W := by simp [smul_eq_mul]
      _ ≤ q.real (V m) := measureReal_mono Set.inter_subset_right (measure_ne_top q (V m))
  have hvan : signedIntegral σ χ = 0 := hvanish χ (hχ_supp.trans Set.inter_subset_left)
  rw [signedIntegral_def] at hvan
  change ∫ x, χ x ∂p - ∫ x, χ x ∂q = 0 at hvan
  linarith

/-- If $\mathrm{div}(\mu) = \sigma$ and $U \subseteq \mathbb{R}^n$ is an open set with
$\lvert\!\lvert\mu\rvert\!\rvert(U) = 0$, then $\lvert\!\lvert\sigma\rvert\!\rvert(U) = 0$. -/
theorem sigma_totalVariation_open_eq_zero_of_hasSignedMeasureDiv {n : ℕ}
    {μ : Charge n} {σ : SignedMeasure (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasSignedMeasureDiv μ σ)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hμU : μ.variation U = 0) :
    σ.totalVariation U = 0 := by
  have hvanish : ∀ (μ' : Charge n) (σ' : SignedMeasure (EuclideanSpace ℝ (Fin n))),
      HasSignedMeasureDiv μ' σ' → μ'.variation U = 0 →
      ∀ ψ : 𝓓(RnOpen n, ℝ), tsupport ψ ⊆ U → signedIntegral σ' ψ = 0 := by
    intro μ' σ' hdiv' hμ'U ψ hψ_supp
    have hgrad_cont := continuous_euclidGradient ψ
    obtain ⟨C, hC⟩ := hgrad_cont.bounded_above_of_compact_support
      (hasCompactSupport_euclidGradient ψ)
    have hae : ∀ᵐ x ∂μ'.variation, ‖euclidGradient ψ x‖ = 0 := by
      have hnotU : ∀ᵐ x ∂μ'.variation, x ∉ U := ae_iff.mpr (by simpa using hμ'U)
      filter_upwards [hnotU] with x hxU
      have hxψ : x ∉ tsupport ψ := fun hmem ↦ hxU (hψ_supp hmem)
      have hzero : euclidGradient ψ x = 0 := by
        ext j; simp only [euclidGradient_apply, PiLp.zero_apply]
        rw [(notMem_tsupport_iff_eventuallyEq.mp hxψ).fderiv_eq]; simp
      simp [hzero]
    have hle := abs_chargePair_le μ' hgrad_cont.measurable (isBounded_of_norm_le C hC)
    rw [integral_eq_zero_of_ae hae] at hle
    rw [(hasSignedMeasureDiv_iff _ _).mp hdiv' ψ, abs_nonpos_iff.mp hle, neg_zero]
  have hpos0 := posPart_open_eq_zero_of_signedIntegral_eq_zero σ hU (hvanish μ σ hdiv hμU)
  have hdiv_neg : HasSignedMeasureDiv (-μ) (-σ) := (hasSignedMeasureDiv_iff _ _).mpr fun ψ ↦ by
    rw [signedIntegral_neg_left, (hasSignedMeasureDiv_iff _ _).mp hdiv ψ, chargePair_neg_left]
  have hneg0 : σ.toJordanDecomposition.negPart U = 0 := by
    simpa [SignedMeasure.toJordanDecomposition_neg] using
      posPart_open_eq_zero_of_signedIntegral_eq_zero (-σ) hU
        (hvanish (-μ) (-σ) hdiv_neg (by simp [hμU]))
  rw [SignedMeasure.totalVariation, add_apply, hpos0, hneg0, add_zero]

/-- If $\mathrm{div}(\mu) = \sigma$, then the support of $\lvert\!\lvert\mu^+\rvert\!\rvert$ is
contained in $\mathrm{supp}(\lvert\!\lvert\mu\rvert\!\rvert) \times [0, \ell]$. -/
theorem support_liftChargeDiv_subset {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {μ : Charge n} {σ : SignedMeasure (EuclideanSpace ℝ (Fin n))}
    (hdiv : HasSignedMeasureDiv μ σ)
    {p : EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ (liftChargeDiv ℓ μ σ).variation.support) :
    piProj n p ∈ μ.variation.support ∧ lastProj n p ∈ Icc 0 ℓ := by
  have hm0 : Measurable (fun x ↦ snocVec n x (0 : ℝ)) := (measurableEmbedding_snocVec 0).measurable
  have hmℓ : Measurable (fun x ↦ snocVec n x ℓ) := (measurableEmbedding_snocVec ℓ).measurable
  constructor
  · by_contra hnot
    obtain ⟨V, ⟨hpV, hV_open⟩, hμV⟩ :=
      (nhds_basis_opens (piProj n p)).notMem_measureSupport.mp hnot
    have hσV := sigma_totalVariation_open_eq_zero_of_hasSignedMeasureDiv hdiv hV_open hμV
    rw [SignedMeasure.totalVariation, add_apply, add_eq_zero] at hσV
    let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := piProj n ⁻¹' V
    have hU_open : IsOpen U := hV_open.preimage (piProj_cont n)
    have hvarU : (liftChargeDiv ℓ μ σ).variation U = 0 := by
      rw [VectorMeasure.variation_apply_eq_zero hU_open.measurableSet]
      intro A hAU hAm
      have hμ0 : μ ((fun x ↦ snocVec n x (0 : ℝ)) ⁻¹' A) = 0 :=
        (VectorMeasure.variation_apply_eq_zero hV_open.measurableSet).mp hμV _
          (fun x hx ↦ by simpa [U] using hAU hx) (hm0 hAm)
      have hμℓ : μ ((fun x ↦ snocVec n x ℓ) ⁻¹' A) = 0 :=
        (VectorMeasure.variation_apply_eq_zero hV_open.measurableSet).mp hμV _
          (fun x hx ↦ by simpa [U] using hAU hx) (hmℓ hAm)
      have hpresymm : (splitCLE n).symm ⁻¹' A ⊆ V ×ˢ univ :=
        fun q hq ↦ ⟨by simpa [U] using hAU hq, trivial⟩
      have hprod_pos :
          ((σ.toJordanDecomposition.posPart.prod (volume.restrict (Icc 0 ℓ))).map
            (splitCLE n).symm) A = 0 := by
        rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hAm]
        exact measure_mono_null hpresymm (by rw [Measure.prod_prod, hσV.1, zero_mul])
      have hprod_neg :
          ((σ.toJordanDecomposition.negPart.prod (volume.restrict (Icc 0 ℓ))).map
            (splitCLE n).symm) A = 0 := by
        rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hAm]
        exact measure_mono_null hpresymm (by rw [Measure.prod_prod, hσV.2, zero_mul])
      rw [liftChargeDiv_apply_measurable ℓ μ σ hAm, hμ0, hμℓ, map_zero, sub_self, zero_sub]
      simp [sigmaProdSigned, sub_apply, Measure.toSignedMeasure_apply_measurable hAm,
        measureReal_def, hprod_pos, hprod_neg]
    exact Measure.notMem_support_iff_exists.mpr ⟨U, hU_open.mem_nhds hpV, hvarU⟩ hp
  · by_contra hnot
    let U : Set (EuclideanSpace ℝ (Fin (n + 1))) := lastProj n ⁻¹' (Icc 0 ℓ)ᶜ
    have hU_open : IsOpen U := isClosed_Icc.isOpen_compl.preimage (lastProj_cont n)
    have hvarU : (liftChargeDiv ℓ μ σ).variation U = 0 := by
      rw [VectorMeasure.variation_apply_eq_zero hU_open.measurableSet]
      intro A hAU hAm
      have hpre0 : (fun x ↦ snocVec n x (0 : ℝ)) ⁻¹' A = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx; exact (by simpa [U] using hAU hx : (0 : ℝ) ∈ (Icc 0 ℓ)ᶜ) (left_mem_Icc.mpr hℓ.le)
      have hpreℓ : (fun x ↦ snocVec n x ℓ) ⁻¹' A = ∅ := by
        ext x; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hx; exact (by simpa [U] using hAU hx : ℓ ∈ (Icc 0 ℓ)ᶜ) (right_mem_Icc.mpr hℓ.le)
      have hprod_zero : ∀ m : Measure (EuclideanSpace ℝ (Fin n)), [IsFiniteMeasure m] →
          ((m.prod (volume.restrict (Icc 0 ℓ))).map (splitCLE n).symm) A = 0 := fun m _ ↦ by
        rw [Measure.map_apply (splitCLE n).symm.continuous.measurable hAm]
        refine measure_mono_null (t := (univ : Set (EuclideanSpace ℝ (Fin n))) ×ˢ (Icc 0 ℓ)ᶜ)
          (fun q hq ↦ ⟨Set.mem_univ _, by simpa [U] using hAU hq⟩) ?_
        rw [Measure.prod_prod, Measure.restrict_apply isClosed_Icc.isOpen_compl.measurableSet,
          Set.compl_inter_self, measure_empty, mul_zero]
      rw [liftChargeDiv_apply_measurable ℓ μ σ hAm, hpre0, hpreℓ, μ.empty, map_zero,
        sub_self, zero_sub]
      simp [sigmaProdSigned, sub_apply, Measure.toSignedMeasure_apply_measurable hAm,
        measureReal_def, hprod_zero]
    exact Measure.notMem_support_iff_exists.mpr ⟨U, hU_open.mem_nhds hnot, hvarU⟩ hp

end BaseStripAndSupport

end Papers.arxiv_2405_13406
