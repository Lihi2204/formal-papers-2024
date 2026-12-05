module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import PaperLib.Analysis.Interpolation.MixedLpDuality
public import Papers.arxiv_2401_02507.Weights
public import Papers.arxiv_2401_02507.WhitneyDecomposition

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count

/-!
# Weighted Mixed-Norm Sequence Spaces and Banach Duality

Formalization of the weighted mixed-norm sequence spaces
$\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and their topological dual identification
(Lemma 4.6) from Subsection 4.3.2 of
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`, ll. 766–775).

## Main declarations

* `seqVerticalWeight`, `seqVerticalMeasure`:
  the vertical counting measure on $\mathbb{Z}$ with density
  $j \mapsto \omega(2^{\gamma j})^k \, 2^{\gamma j (\alpha + 1 + q/p)}$.
* `eMixedSeqNorm`, `MemMixedSeq`, `MixedSeqSpace`, `MemMixedSeq.toMixedSeq`:
  the weighted mixed-norm sequence space $\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
  realized directly as `MeasureTheory.MixedLp`, inheriting Banach space structure,
  completeness, and `tsum` norm characterizations.
* `seqSesquiPairing`, `summable_seqSesquiPairing`, `norm_seqSesquiPairing_le`,
  `exists_unique_seqDual_repr`, `mixedSeqDualEquiv`:
  duality identification
  $\ell^{p',q'}_{\omega^{k(1-q')},\alpha} \simeq_{\mathbb{C}}^* (\ell^{p,q}_{\omega^k,\alpha})^*$
  under the sesquilinear pairing
  $\langle \mu, \lambda \rangle = \sum_{(j,l) \in \mathbb{Z} \times \mathbb{Z}}
  \mu_{l,j} \overline{\lambda_{l,j}} 2^{\gamma j (\alpha + 2)}$ (`lem:dualsmallspaces`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`, ll. 766–775):
* l. 767: `seqVerticalMeasure`, `eMixedSeqNorm`, `MemMixedSeq`, `MixedSeqSpace`.
* `\label{lem:dualsmallspaces}` and `\label{eq:smallpairing}` (`ll. 769–775`):
  `seqSesquiPairing`, `exists_unique_seqDual_repr`, `mixedSeqDualEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Vertical Counting Measure and Weighted Mixed-Norm Sequence Spaces -/

section SequenceSpace

/-- The vertical weight $j \mapsto \omega(2^{\gamma j})^k \, 2^{\gamma j (\alpha + 1 + q/p)}$
on $\mathbb{Z}$ (`l. 767`). -/
def seqVerticalWeight (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) (j : ℤ) : ℝ :=
  (weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ k *
    (2 : ℝ) ^ (γ * (j : ℝ) * (α + 1 + q / p))

theorem seqVerticalWeight_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) (j : ℤ) :
    seqVerticalWeight Φ ε k α γ p q j =
      (weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ k *
        (2 : ℝ) ^ (γ * (j : ℝ) * (α + 1 + q / p)) := rfl

/-- Positivity of `seqVerticalWeight` at every vertical index `j : ℤ`. -/
theorem seqVerticalWeight_pos (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) (j : ℤ) :
    0 < seqVerticalWeight Φ ε k α γ p q j :=
  mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε _) _)
    (Real.rpow_pos_of_pos zero_lt_two _)

/-- The outer vertical weighted counting measure on $\mathbb{Z}$ defining
$\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ (`l. 767`). -/
def seqVerticalMeasure (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) : Measure ℤ :=
  Measure.count.withDensity (fun j : ℤ ↦ ENNReal.ofReal
    ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ k *
      (2 : ℝ) ^ (γ * (j : ℝ) * (α + 1 + q / p))))

theorem seqVerticalMeasure_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) :
    seqVerticalMeasure Φ ε k α γ p q =
      Measure.count.withDensity (fun j : ℤ ↦ ENNReal.ofReal
        ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ k *
          (2 : ℝ) ^ (γ * (j : ℝ) * (α + 1 + q / p)))) := rfl

theorem seqVerticalMeasure_eq_withDensity_seqVerticalWeight
    (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) :
    seqVerticalMeasure Φ ε k α γ p q =
      Measure.count.withDensity (fun j : ℤ ↦ ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)) :=
  rfl

/-- `seqVerticalMeasure` is `σ`-finite on `ℤ`. -/
theorem sigmaFinite_seqVerticalMeasure (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) :
    SigmaFinite (seqVerticalMeasure Φ ε k α γ p q) := by
  rw [seqVerticalMeasure_def]
  exact SigmaFinite.withDensity fun j ↦ Real.toNNReal _

/-- Every singleton `{j}` has strictly positive `seqVerticalMeasure`. -/
theorem seqVerticalMeasure_singleton_pos (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) (j : ℤ) :
    0 < seqVerticalMeasure Φ ε k α γ p q {j} := by
  rw [seqVerticalMeasure_eq_withDensity_seqVerticalWeight,
    withDensity_apply _ (measurableSet_singleton j), lintegral_singleton]
  simpa using ENNReal.ofReal_pos.mpr (seqVerticalWeight_pos Φ ε k α γ p q j)

/-- Product-measure a.e. equality on `(seqVerticalMeasure ...).prod Measure.count` coincides
with pointwise equality on `ℤ × ℤ`. -/
theorem ae_prod_seqVerticalMeasure_iff {α' : Type*}
    {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ} {f g : ℤ × ℤ → α'} :
    f =ᵐ[(seqVerticalMeasure Φ ε k α γ p q).prod Measure.count] g ↔ ∀ jl : ℤ × ℤ, f jl = g jl := by
  have : SigmaFinite (seqVerticalMeasure Φ ε k α γ p q) :=
    sigmaFinite_seqVerticalMeasure Φ ε k α γ p q
  refine ⟨fun h ⟨j, l⟩ ↦ ?_, fun h ↦ Eventually.of_forall h⟩
  by_contra hne
  have hpos : 0 < ((seqVerticalMeasure Φ ε k α γ p q).prod Measure.count) {(j, l)} := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.count_singleton' (measurableSet_singleton l), mul_one]
    exact seqVerticalMeasure_singleton_pos Φ ε k α γ p q j
  have hsub : ({(j, l)} : Set (ℤ × ℤ)) ⊆ {p_jl | f p_jl ≠ g p_jl} := by
    intro x hx; rw [Set.mem_singleton_iff] at hx; subst hx; exact hne
  exact hpos.ne' (measure_mono_null hsub (ae_iff.mp h))

/-- The extended weighted mixed-norm sequence seminorm
$\|\lambda\|_{\ell^{p,q}_{\omega^k,\alpha}}$ on $\mathbb{Z} \times \mathbb{Z}$
(indexed by `(j, l)` with outer vertical index `j` and inner horizontal index `l`, `l. 767`). -/
def eMixedSeqNorm (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ)
    (lam : ℤ × ℤ → ℂ) : ℝ≥0∞ :=
  MeasureTheory.eProdLpNorm lam (ENNReal.ofReal q) (ENNReal.ofReal p)
    (seqVerticalMeasure Φ ε k α γ p q) Measure.count

theorem eMixedSeqNorm_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ)
    (lam : ℤ × ℤ → ℂ) :
    eMixedSeqNorm Φ ε k α γ p q lam =
      MeasureTheory.eProdLpNorm lam (ENNReal.ofReal q) (ENNReal.ofReal p)
        (seqVerticalMeasure Φ ε k α γ p q) Measure.count := rfl

@[simp, grind =]
theorem eMixedSeqNorm_zero (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) :
    eMixedSeqNorm Φ ε k α γ p q 0 = 0 := by
  simp [eMixedSeqNorm_def]

/-- Explicit `tsum` formula for `eMixedSeqNorm` when `0 < p` and `0 < q` (`l. 767`). -/
theorem eMixedSeqNorm_eq_tsum {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (lam : ℤ × ℤ → ℂ) :
    eMixedSeqNorm Φ ε k α γ p q lam =
      (∑' j : ℤ, (∑' l : ℤ, ‖lam (j, l)‖ₑ ^ p) ^ (q / p) *
        ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)) ^ (1 / q) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hinner : ∀ j : ℤ,
      eLpNorm (fun l : ℤ ↦ lam (j, l)) (ENNReal.ofReal p) Measure.count =
        (∑' l : ℤ, ‖lam (j, l)‖ₑ ^ p) ^ (1 / p) := by
    intro j
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      Measurable.of_discrete.aestronglyMeasurable, lintegral_count, ENNReal.toReal_ofReal hp.le]
  rw [eMixedSeqNorm_def, MeasureTheory.eProdLpNorm_def]
  simp_rw [hinner]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top
    Measurable.of_discrete.aestronglyMeasurable,
    seqVerticalMeasure_eq_withDensity_seqVerticalWeight,
    lintegral_withDensity_eq_lintegral_mul Measure.count
      Measurable.of_discrete Measurable.of_discrete,
    lintegral_count, ENNReal.toReal_ofReal hq.le]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [Pi.mul_apply, eNorm_eq_self]
  rw [← ENNReal.rpow_mul, one_div_mul_eq_div, mul_comm]

/-- Membership predicate for the weighted mixed-norm sequence space
$\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ (`l. 767`). -/
def MemMixedSeq (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ)
    (lam : ℤ × ℤ → ℂ) : Prop :=
  MeasureTheory.MemProdLp lam (ENNReal.ofReal q) (ENNReal.ofReal p)
    (seqVerticalMeasure Φ ε k α γ p q) Measure.count

theorem memMixedSeq_def (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ)
    (lam : ℤ × ℤ → ℂ) :
    MemMixedSeq Φ ε k α γ p q lam =
      MeasureTheory.MemProdLp lam (ENNReal.ofReal q) (ENNReal.ofReal p)
        (seqVerticalMeasure Φ ε k α γ p q) Measure.count := rfl

@[simp, grind =]
theorem memMixedSeq_iff (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ)
    (lam : ℤ × ℤ → ℂ) :
    MemMixedSeq Φ ε k α γ p q lam ↔ eMixedSeqNorm Φ ε k α γ p q lam < ∞ := by
  rw [memMixedSeq_def, MeasureTheory.memProdLp_iff, eMixedSeqNorm_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Measurable.of_discrete.aestronglyMeasurable, h⟩⟩

/-- The weighted mixed-norm sequence space $\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
(`l. 767`), realized directly as `MeasureTheory.MixedLp`. -/
abbrev MixedSeqSpace (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) : Type :=
  ↥(MeasureTheory.MixedLp ℂ (β₁ := ℤ) (β₂ := ℤ) (ENNReal.ofReal q) (ENNReal.ofReal p)
    (seqVerticalMeasure Φ ε k α γ p q) Measure.count)

/-- Construct an element of `MixedSeqSpace` from a sequence satisfying `MemMixedSeq`. -/
def MemMixedSeq.toMixedSeq {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    {lam : ℤ × ℤ → ℂ} (hlam : MemMixedSeq Φ ε k α γ p q lam) :
    MixedSeqSpace Φ ε k α γ p q :=
  MeasureTheory.MemProdLp.toMixedLp lam hlam

@[simp]
theorem coeFn_toMixedSeq {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    {lam : ℤ × ℤ → ℂ} (hlam : MemMixedSeq Φ ε k α γ p q lam) (jl : ℤ × ℤ) :
    (hlam.toMixedSeq : ℤ × ℤ → ℂ) jl = lam jl :=
  (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MemProdLp.coeFn_toMixedLp hlam)) jl

@[ext]
theorem mixedSeqSpace_ext {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    {lam₁ lam₂ : MixedSeqSpace Φ ε k α γ p q} (h : ∀ jl : ℤ × ℤ, lam₁ jl = lam₂ jl) :
    lam₁ = lam₂ :=
  MeasureTheory.MixedLp.ext (ae_prod_seqVerticalMeasure_iff.mpr h)

@[simp]
theorem norm_toMixedSeq {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    {lam : ℤ × ℤ → ℂ} (hlam : MemMixedSeq Φ ε k α γ p q lam) :
    ‖hlam.toMixedSeq‖ = ENNReal.toReal (eMixedSeqNorm Φ ε k α γ p q lam) :=
  MeasureTheory.MixedLp.norm_toMixedLp lam hlam

theorem norm_mixedSeqSpace_eq_tsum {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) (lam : MixedSeqSpace Φ ε k α γ p q) :
    ‖lam‖ = ENNReal.toReal
      ((∑' j : ℤ, (∑' l : ℤ, ‖lam (j, l)‖ₑ ^ p) ^ (q / p) *
        ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)) ^ (1 / q)) := by
  rw [MeasureTheory.MixedLp.norm_def, ← eMixedSeqNorm_def, eMixedSeqNorm_eq_tsum hp hq]

end SequenceSpace

/-! ### 2. Sesquilinear Pairing and Topological Dual Identification (`lem:dualsmallspaces`) -/

section SequenceDuality

/-- The sesquilinear pairing $\langle \mu, \lambda \rangle =
\sum_{(j,l) \in \mathbb{Z} \times \mathbb{Z}} \mu_{l,j} \overline{\lambda_{l,j}}
2^{\gamma j (\alpha + 2)}$ between $\ell^{p',q'}_{\omega^{k(1-q')},\alpha}$ and
$\ell^{p,q}_{\omega^k,\alpha}$ (`eq:smallpairing`, l. 772). -/
def seqSesquiPairing (α γ : ℝ) (μ lam : ℤ × ℤ → ℂ) : ℂ :=
  ∑' p_jl : ℤ × ℤ, μ (p_jl.1, p_jl.2) * star (lam (p_jl.1, p_jl.2)) *
    ((2 ^ (γ * (p_jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ)

theorem seqSesquiPairing_def (α γ : ℝ) (μ lam : ℤ × ℤ → ℂ) :
    seqSesquiPairing α γ μ lam =
      ∑' p_jl : ℤ × ℤ, μ (p_jl.1, p_jl.2) * star (lam (p_jl.1, p_jl.2)) *
        ((2 ^ (γ * (p_jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ) := rfl

/-- Conjugating `seqSesquiPairing α γ μ lam` swaps `μ` and `lam`. -/
theorem star_seqSesquiPairing (α γ : ℝ) (μ lam : ℤ × ℤ → ℂ) :
    star (seqSesquiPairing α γ μ lam) = seqSesquiPairing α γ lam μ := by
  rw [seqSesquiPairing_def, seqSesquiPairing_def, Complex.star_def, Complex.conj_tsum]
  congr 1 with p_jl
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

/-- Involution identity `(k * (1 - q')) * (1 - q) = k` for conjugate exponents `1/q + 1/q' = 1`. -/
theorem mul_one_sub_mul_one_sub_eq_self {q q' : ℝ} (hq : q.HolderConjugate q') (k : ℝ) :
    (k * (1 - q')) * (1 - q) = k := by
  have hinv : q⁻¹ + q'⁻¹ = 1 := hq.inv_add_inv_eq_one
  have hq0 : q ≠ 0 := hq.ne_zero
  have hq'0 : q' ≠ 0 := hq.symm.ne_zero
  have hprod : (1 - q') * (1 - q) = 1 := by
    field_simp [hq0, hq'0] at hinv ⊢
    linarith
  rw [mul_assoc, hprod, mul_one]

/-- The vertical ratio $2^{\gamma j (\alpha + 2)} / W_1(j)$ connecting `seqVerticalMeasure`
for $(k, p, q)$ and $(k(1 - q'), p', q')$. -/
def seqDualWeightRatio (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) (j : ℤ) : ℝ :=
  (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) / seqVerticalWeight Φ ε k α γ p q j

theorem seqDualWeightRatio_pos (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) (j : ℤ) :
    0 < seqDualWeightRatio Φ ε k α γ p q j :=
  div_pos (Real.rpow_pos_of_pos zero_lt_two _) (seqVerticalWeight_pos Φ ε k α γ p q j)

/-- Key exponent identity for Lemma 4.6:
$W_1'(j) = \bigl(2^{\gamma j(\alpha+2)} / W_1(j)\bigr)^{q'} W_1(j)$. -/
theorem seqVerticalWeight_dual_eq {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (j : ℤ) :
    seqVerticalWeight Φ ε (k * (1 - q')) α γ p' q' j =
      (seqDualWeightRatio Φ ε k α γ p q j) ^ q' * seqVerticalWeight Φ ε k α γ p q j := by
  set a : ℝ := weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))
  set b : ℝ := (2 : ℝ) ^ (γ * (j : ℝ))
  have ha : 0 < a := weightOmega_pos Φ ε _
  have hb : 0 < b := Real.rpow_pos_of_pos zero_lt_two _
  have hb2 : (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) = b ^ (α + 2) := by
    simp [b, Real.rpow_mul zero_le_two]
  have h1 : seqVerticalWeight Φ ε k α γ p q j = a ^ k * b ^ (α + 1 + q / p) := by
    simp [seqVerticalWeight_def, a, b, Real.rpow_mul zero_le_two]
  have h2 : seqVerticalWeight Φ ε (k * (1 - q')) α γ p' q' j =
      a ^ (k * (1 - q')) * b ^ (α + 1 + q' / p') := by
    simp [seqVerticalWeight_def, a, b, Real.rpow_mul zero_le_two]
  have hq_rel : q * (1 - q') = -q' := by
    have hq_inv : q⁻¹ + q'⁻¹ = 1 := hq.inv_add_inv_eq_one
    have hq0 : q ≠ 0 := hq.ne_zero
    have hq'0 : q' ≠ 0 := hq.symm.ne_zero
    field_simp [hq0, hq'0] at hq_inv ⊢
    linarith
  have hp_rel : (1 - 1 / p) * q' = q' / p' := by
    have hp_inv : p⁻¹ + p'⁻¹ = 1 := hp.inv_add_inv_eq_one
    have h1p : 1 - 1 / p = 1 / p' := by rw [one_div, one_div]; linarith
    rw [h1p, one_div_mul_eq_div]
  have hexp_a : k - k * q' = k * (1 - q') := by ring
  have hexp_b : (α + 2) * q' + ((α + 1 + q / p) - (α + 1 + q / p) * q') = α + 1 + q' / p' := by
    calc (α + 2) * q' + ((α + 1 + q / p) - (α + 1 + q / p) * q')
        = (α + 1) + (1 - 1 / p) * q' + (q * (1 - q') + q') / p := by ring
      _ = α + 1 + q' / p' := by rw [hp_rel, hq_rel]; ring
  calc seqVerticalWeight Φ ε (k * (1 - q')) α γ p' q' j
      = a ^ (k * (1 - q')) * b ^ (α + 1 + q' / p') := h2
    _ = a ^ (k - k * q') * b ^ ((α + 2) * q' + ((α + 1 + q / p) - (α + 1 + q / p) * q')) := by
        rw [hexp_a, hexp_b]
    _ = (a ^ k / a ^ (k * q')) * (b ^ ((α + 2) * q') * (b ^ (α + 1 + q / p) /
          b ^ ((α + 1 + q / p) * q'))) := by
        rw [Real.rpow_sub ha, Real.rpow_add hb, Real.rpow_sub hb]
    _ = (b ^ ((α + 2) * q') / (a ^ (k * q') * b ^ ((α + 1 + q / p) * q'))) *
          (a ^ k * b ^ (α + 1 + q / p)) := by ring
    _ = (seqDualWeightRatio Φ ε k α γ p q j) ^ q' * seqVerticalWeight Φ ε k α γ p q j := by
        rw [seqDualWeightRatio, hb2, h1,
          div_rpow (Real.rpow_pos_of_pos hb _).le
            (mul_pos (Real.rpow_pos_of_pos ha _) (Real.rpow_pos_of_pos hb _)).le,
          Real.mul_rpow (Real.rpow_pos_of_pos ha _).le (Real.rpow_pos_of_pos hb _).le,
          ← Real.rpow_mul hb.le, ← Real.rpow_mul ha.le, ← Real.rpow_mul hb.le]

/-- Pointwise density transport map from $\ell^{p',q'}_{\omega^{k(1-q')},\alpha}$ into
$L^{q'}(\nu_1; \ell^{p'})$. -/
def seqWeightedDualRaw (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ)
    (μ : ℤ × ℤ → ℂ) (jl : ℤ × ℤ) : ℂ :=
  star (μ jl) * ((seqDualWeightRatio Φ ε k α γ p q jl.1 : ℝ) : ℂ)

theorem eProdLpNorm_seqWeightedDualRaw {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q') (μ : ℤ × ℤ → ℂ) :
    MeasureTheory.eProdLpNorm (seqWeightedDualRaw Φ ε k α γ p q μ)
      (ENNReal.ofReal q') (ENNReal.ofReal p')
      (seqVerticalMeasure Φ ε k α γ p q) Measure.count =
    eMixedSeqNorm Φ ε (k * (1 - q')) α γ p' q' μ := by
  have hp'0 : ENNReal.ofReal p' ≠ 0 := (ENNReal.ofReal_pos.mpr hp.symm.pos).ne'
  have hq'0 : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq.symm.pos).ne'
  have hinner : ∀ j : ℤ,
      eLpNorm (fun l : ℤ ↦ seqWeightedDualRaw Φ ε k α γ p q μ (j, l))
        (ENNReal.ofReal p') Measure.count =
      (∑' l : ℤ, ‖μ (j, l)‖ₑ ^ p') ^ (1 / p') *
        ENNReal.ofReal (seqDualWeightRatio Φ ε k α γ p q j) := by
    intro j
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 ENNReal.ofReal_ne_top
      Measurable.of_discrete.aestronglyMeasurable, lintegral_count, ENNReal.toReal_ofReal
      hp.symm.pos.le]
    have hterm : ∀ l : ℤ,
        ‖seqWeightedDualRaw Φ ε k α γ p q μ (j, l)‖ₑ ^ p' =
          ‖μ (j, l)‖ₑ ^ p' * ENNReal.ofReal (seqDualWeightRatio Φ ε k α γ p q j) ^ p' := by
      intro l
      dsimp only [seqWeightedDualRaw]
      rw [eNorm_mul, Complex.star_def, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (seqDualWeightRatio_pos Φ ε k α γ p q j).le,
        ofReal_norm, ENNReal.mul_rpow_of_nonneg _ _ hp.symm.pos.le]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.symm.pos.le),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp.symm.ne_zero, ENNReal.rpow_one]
  rw [MeasureTheory.eProdLpNorm_def]
  simp_rw [hinner]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 ENNReal.ofReal_ne_top
    Measurable.of_discrete.aestronglyMeasurable,
    seqVerticalMeasure_eq_withDensity_seqVerticalWeight,
    lintegral_withDensity_eq_lintegral_mul Measure.count
      Measurable.of_discrete Measurable.of_discrete,
    lintegral_count, ENNReal.toReal_ofReal hq.symm.pos.le,
    eMixedSeqNorm_eq_tsum hp.symm.pos hq.symm.pos]
  congr 1
  refine tsum_congr fun j ↦ ?_
  simp only [Pi.mul_apply, eNorm_eq_self]
  rw [ENNReal.mul_rpow_of_nonneg _ _ hq.symm.pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div,
    mul_comm (ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)), mul_assoc]
  congr 2
  rw [ENNReal.ofReal_rpow_of_pos (seqDualWeightRatio_pos Φ ε k α γ p q j) (p := q'),
    ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos (seqDualWeightRatio_pos Φ ε k α γ p q j) _).le,
    ← seqVerticalWeight_dual_eq hp hq j]

/-- Underlying map of `seqDualIsoLi` into $L^{q'}(\nu_1; \ell^{p'})$. -/
def seqDualIsoLiFun {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q') :
    MeasureTheory.MixedLp ℂ (β₁ := ℤ) (β₂ := ℤ) (ENNReal.ofReal q') (ENNReal.ofReal p')
      (seqVerticalMeasure Φ ε k α γ p q) Measure.count :=
  have hmem : MeasureTheory.MemProdLp (seqWeightedDualRaw Φ ε k α γ p q (⇑μ))
      (ENNReal.ofReal q') (ENNReal.ofReal p')
      (seqVerticalMeasure Φ ε k α γ p q) Measure.count := by
    rw [MeasureTheory.memProdLp_iff, eProdLpNorm_seqWeightedDualRaw hp hq]
    exact ⟨Measurable.of_discrete.aestronglyMeasurable, μ.prop⟩
  hmem.toMixedLp (seqWeightedDualRaw Φ ε k α γ p q (⇑μ))

@[simp]
theorem seqDualIsoLiFun_apply {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q') (jl : ℤ × ℤ) :
    (seqDualIsoLiFun hp hq μ) jl = seqWeightedDualRaw Φ ε k α γ p q (⇑μ) jl := by
  have hmem : MeasureTheory.MemProdLp (seqWeightedDualRaw Φ ε k α γ p q (⇑μ))
      (ENNReal.ofReal q') (ENNReal.ofReal p')
      (seqVerticalMeasure Φ ε k α γ p q) Measure.count := by
    rw [MeasureTheory.memProdLp_iff, eProdLpNorm_seqWeightedDualRaw hp hq]
    exact ⟨Measurable.of_discrete.aestronglyMeasurable, μ.prop⟩
  exact (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MemProdLp.coeFn_toMixedLp hmem)) jl

/-- Conjugate-linear isometric embedding of $\ell^{p',q'}_{\omega^{k(1-q')},\alpha}$ into
$L^{q'}(\nu_1; \ell^{p'})$. -/
def seqDualIsoLi {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q' →ₗᵢ⋆[ℂ]
      MeasureTheory.MixedLp ℂ (β₁ := ℤ) (β₂ := ℤ) (ENNReal.ofReal q') (ENNReal.ofReal p')
        (seqVerticalMeasure Φ ε k α γ p q) Measure.count where
  toFun := seqDualIsoLiFun hp hq
  map_add' μ₁ μ₂ := by
    apply MeasureTheory.MixedLp.ext
    rw [ae_prod_seqVerticalMeasure_iff]
    intro jl
    have hadd : (⇑(μ₁ + μ₂) : ℤ × ℤ → ℂ) jl = (⇑μ₁ : ℤ × ℤ → ℂ) jl + (⇑μ₂ : ℤ × ℤ → ℂ) jl :=
      (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_add μ₁ μ₂)) jl
    rw [seqDualIsoLiFun_apply, (ae_prod_seqVerticalMeasure_iff.mp
      (MeasureTheory.MixedLp.coeFn_add _ _)) jl, Pi.add_apply,
      seqDualIsoLiFun_apply, seqDualIsoLiFun_apply]
    dsimp only [seqWeightedDualRaw]
    rw [hadd, star_add, add_mul]
  map_smul' c μ := by
    apply MeasureTheory.MixedLp.ext
    rw [ae_prod_seqVerticalMeasure_iff]
    intro jl
    have hsmul : (⇑(c • μ) : ℤ × ℤ → ℂ) jl = c • (⇑μ : ℤ × ℤ → ℂ) jl :=
      (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_smul c μ)) jl
    rw [seqDualIsoLiFun_apply, (ae_prod_seqVerticalMeasure_iff.mp
      (MeasureTheory.MixedLp.coeFn_smul _ _)) jl, Pi.smul_apply, seqDualIsoLiFun_apply]
    dsimp only [seqWeightedDualRaw]
    rw [hsmul, smul_eq_mul, smul_eq_mul, star_mul, Complex.star_def, mul_assoc, mul_left_comm]
  norm_map' μ := by
    change ‖seqDualIsoLiFun hp hq μ‖ = ‖μ‖
    dsimp only [seqDualIsoLiFun]
    rw [MeasureTheory.MixedLp.norm_toMixedLp, eProdLpNorm_seqWeightedDualRaw hp hq]
    rfl

/-- Isometric conjugate-linear isomorphism between $\ell^{p',q'}_{\omega^{k(1-q')},\alpha}$ and
$L^{q'}(\nu_1; \ell^{p'})$. -/
def seqDualIso {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q' ≃ₗᵢ⋆[ℂ]
      MeasureTheory.MixedLp ℂ (β₁ := ℤ) (β₂ := ℤ) (ENNReal.ofReal q') (ENNReal.ofReal p')
        (seqVerticalMeasure Φ ε k α γ p q) Measure.count := by
  refine LinearIsometryEquiv.ofSurjective (seqDualIsoLi hp hq) fun g ↦ ?_
  let r : ℤ → ℝ := seqDualWeightRatio Φ ε k α γ p q
  let μ₀ : ℤ × ℤ → ℂ := fun jl ↦ star (g jl) * (((r jl.1)⁻¹ : ℝ) : ℂ)
  have hback : seqWeightedDualRaw Φ ε k α γ p q μ₀ = ⇑g := by
    ext jl
    have hr : r jl.1 ≠ 0 := (seqDualWeightRatio_pos Φ ε k α γ p q jl.1).ne'
    dsimp only [seqWeightedDualRaw, μ₀, r]
    rw [star_mul, star_star, Complex.star_def, Complex.conj_ofReal, mul_right_comm,
      ← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one, one_mul]
  have hμ₀ : MemMixedSeq Φ ε (k * (1 - q')) α γ p' q' μ₀ := by
    rw [memMixedSeq_iff, ← eProdLpNorm_seqWeightedDualRaw hp hq, hback]
    exact g.prop
  refine ⟨hμ₀.toMixedSeq, ?_⟩
  apply MeasureTheory.MixedLp.ext
  rw [ae_prod_seqVerticalMeasure_iff]
  intro jl
  dsimp only [seqDualIsoLi, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [seqDualIsoLiFun_apply]
  have hfn : seqWeightedDualRaw Φ ε k α γ p q (⇑hμ₀.toMixedSeq) jl =
      seqWeightedDualRaw Φ ε k α γ p q μ₀ jl := by
    simp [seqWeightedDualRaw, coeFn_toMixedSeq]
  rw [hfn, congrFun hback jl]

@[simp]
theorem seqDualIso_apply {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q') (jl : ℤ × ℤ) :
    (seqDualIso hp hq μ) jl = seqWeightedDualRaw Φ ε k α γ p q (⇑μ) jl := by
  change (seqDualIsoLi hp hq μ) jl = _
  exact seqDualIsoLiFun_apply hp hq μ jl

private theorem integrable_seqDualIso_mul {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q')
    (lam : MixedSeqSpace Φ ε k α γ p q) :
    Integrable (fun jl : ℤ × ℤ ↦ (seqDualIso hp hq μ) jl * lam jl)
      ((seqVerticalMeasure Φ ε k α γ p q).prod Measure.count) := by
  have : SigmaFinite (seqVerticalMeasure Φ ε k α γ p q) :=
    sigmaFinite_seqVerticalMeasure Φ ε k α γ p q
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := hq.ennrealOfReal
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := hp.ennrealOfReal
  exact MeasureTheory.MixedLp.integrable_mul
    (q := ENNReal.ofReal q) (q' := ENNReal.ofReal q')
    (r := ENNReal.ofReal p) (r' := ENNReal.ofReal p')
    (seqDualIso hp hq μ) lam

private lemma summable_mul_withDensity_count {w : ℤ → ℝ} (hw : ∀ j : ℤ, 0 < w j)
    {f : ℤ × ℤ → ℂ}
    (hint : Integrable f
      ((Measure.count.withDensity fun j : ℤ ↦ ENNReal.ofReal (w j)).prod Measure.count)) :
    Summable (fun jl : ℤ × ℤ ↦ ((w jl.1 : ℝ) : ℂ) * f jl) := by
  let μ : Measure (ℤ × ℤ) :=
    (Measure.count.withDensity fun j : ℤ ↦ ENNReal.ofReal (w j)).prod Measure.count
  have hmeas : ∀ jl : ℤ × ℤ, μ {jl} = ENNReal.ofReal (w jl.1) := fun jl ↦ by
    dsimp only [μ]
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      withDensity_apply _ (measurableSet_singleton jl.1), lintegral_singleton,
      Measure.count_singleton jl.1, Measure.count_singleton jl.2, mul_one, mul_one]
  change Integrable f μ at hint
  rw [← Measure.sum_smul_dirac μ,
    integrable_sum_dirac_iff fun jl ↦ (hmeas jl).symm ▸ ENNReal.ofReal_ne_top] at hint
  refine Summable.of_norm ?_
  refine hint.congr fun jl ↦ ?_
  rw [hmeas jl, ENNReal.toReal_ofReal (hw jl.1).le, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (hw jl.1).le]

private lemma summable_seqSesquiPairing_aux {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q')
    (lam : MixedSeqSpace Φ ε k α γ p q) :
    Summable (fun jl : ℤ × ℤ ↦
      star (μ jl) * lam jl * ((2 ^ (γ * (jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ)) := by
  have hq'1 : Fact (1 ≤ ENNReal.ofReal q') := ⟨ENNReal.one_le_ofReal.mpr hq.symm.lt.le⟩
  have hp'1 : Fact (1 ≤ ENNReal.ofReal p') := ⟨ENNReal.one_le_ofReal.mpr hp.symm.lt.le⟩
  have hsum := summable_mul_withDensity_count (seqVerticalWeight_pos Φ ε k α γ p q)
    (integrable_seqDualIso_mul hp hq μ lam)
  refine hsum.congr fun jl ↦ ?_
  rw [seqDualIso_apply, seqWeightedDualRaw, seqDualWeightRatio, Complex.ofReal_div]
  have hw_ne : ((seqVerticalWeight Φ ε k α γ p q jl.1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (seqVerticalWeight_pos Φ ε k α γ p q jl.1).ne'
  field_simp [hw_ne]

/-- Summability of the series defining `seqSesquiPairing α γ μ lam` for
$\mu \in \ell^{p',q'}_{\omega^{k(1-q')},\alpha}$ and $\lambda \in \ell^{p,q}_{\omega^k,\alpha}$. -/
theorem summable_seqSesquiPairing {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q')
    (lam : MixedSeqSpace Φ ε k α γ p q) :
    Summable (fun p_jl : ℤ × ℤ ↦ μ (p_jl.1, p_jl.2) * star (lam (p_jl.1, p_jl.2)) *
      ((2 ^ (γ * (p_jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ)) := by
  have h1 := Complex.summable_conj.mpr (summable_seqSesquiPairing_aux hp hq μ lam)
  refine h1.congr fun p_jl ↦ ?_
  simp only [map_mul, Complex.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Complex.conj_ofReal]

/-- Isometric conjugate-linear identification
$\ell^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+) \simeq_{\mathbb{C}}^*
(\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+))^*$ (`lem:dualsmallspaces`, ll. 769–775). -/
def mixedSeqDualEquiv {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q' ≃ₗᵢ⋆[ℂ]
      StrongDual ℂ (MixedSeqSpace Φ ε k α γ p q) := by
  have : SigmaFinite (seqVerticalMeasure Φ ε k α γ p q) :=
    sigmaFinite_seqVerticalMeasure Φ ε k α γ p q
  have : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := hq.ennrealOfReal
  have : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := hp.ennrealOfReal
  have hq_lt : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hq.lt
  have hp_lt : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp.lt
  exact (seqDualIso hp hq).trans
    (MeasureTheory.MixedLp.dualEquiv ℂ (ENNReal.ofReal q) (ENNReal.ofReal q')
      (ENNReal.ofReal p) (ENNReal.ofReal p')
      (seqVerticalMeasure Φ ε k α γ p q) Measure.count
      hq_lt ENNReal.ofReal_ne_top hp_lt ENNReal.ofReal_ne_top)

/-- Evaluation of `mixedSeqDualEquiv` in terms of `seqSesquiPairing` (`eq:smallpairing`). -/
@[simp]
theorem mixedSeqDualEquiv_apply {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q')
    (lam : MixedSeqSpace Φ ε k α γ p q) :
    mixedSeqDualEquiv hp hq μ lam = star (seqSesquiPairing α γ (⇑μ) (⇑lam)) := by
  have hsf : SigmaFinite (seqVerticalMeasure Φ ε k α γ p q) :=
    sigmaFinite_seqVerticalMeasure Φ ε k α γ p q
  have hqc : (ENNReal.ofReal q).HolderConjugate (ENNReal.ofReal q') := hq.ennrealOfReal
  have hpc : (ENNReal.ofReal p).HolderConjugate (ENNReal.ofReal p') := hp.ennrealOfReal
  have hq_lt : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hq.lt
  have hp_lt : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp.lt
  have hint := integrable_seqDualIso_mul hp hq μ lam
  have heval : mixedSeqDualEquiv hp hq μ lam =
      ∫ jl : ℤ × ℤ, (seqDualIso hp hq μ) jl * lam jl
        ∂((seqVerticalMeasure Φ ε k α γ p q).prod Measure.count) := by
    rw [mixedSeqDualEquiv, LinearIsometryEquiv.trans_apply]
    exact MeasureTheory.MixedLp.dualEquiv_apply hq_lt ENNReal.ofReal_ne_top
      hp_lt ENNReal.ofReal_ne_top (seqDualIso hp hq μ) lam
  rw [heval, integral_countable hint, seqSesquiPairing_def, Complex.star_def, Complex.conj_tsum]
  congr 1 with jl
  have hmeas_jl :
      ((seqVerticalMeasure Φ ε k α γ p q).prod Measure.count).real {jl} =
        seqVerticalWeight Φ ε k α γ p q jl.1 := by
    rw [Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      seqVerticalMeasure_eq_withDensity_seqVerticalWeight,
      withDensity_apply _ (measurableSet_singleton jl.1), lintegral_singleton,
      Measure.count_singleton jl.1, Measure.count_singleton jl.2, mul_one, mul_one,
      ENNReal.toReal_ofReal (seqVerticalWeight_pos Φ ε k α γ p q jl.1).le]
  rw [hmeas_jl, Complex.real_smul, seqDualIso_apply, seqWeightedDualRaw, seqDualWeightRatio,
    Complex.ofReal_div]
  have hw_ne : ((seqVerticalWeight Φ ε k α γ p q jl.1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (seqVerticalWeight_pos Φ ε k α γ p q jl.1).ne'
  have hval : ((seqVerticalWeight Φ ε k α γ p q jl.1 : ℝ) : ℂ) *
      (star (μ jl) *
        ((((2 ^ (γ * (jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ) /
          ((seqVerticalWeight Φ ε k α γ p q jl.1 : ℝ) : ℂ))) * lam jl) =
      star (μ jl) * lam jl * ((2 ^ (γ * (jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ) := by
    field_simp [hw_ne]
  rw [hval]
  simp only [map_mul, Complex.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, Complex.conj_ofReal]

/-- Conjugate evaluation of `mixedSeqDualEquiv` matching `eq:smallpairing`. -/
theorem star_mixedSeqDualEquiv_apply {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q')
    (lam : MixedSeqSpace Φ ε k α γ p q) :
    star (mixedSeqDualEquiv hp hq μ lam) = seqSesquiPairing α γ (⇑μ) (⇑lam) := by
  rw [mixedSeqDualEquiv_apply hp hq, star_star]

/-- Hölder pairing inequality $|\langle \mu, \lambda \rangle| \le \|\mu\| \, \|\lambda\|$. -/
theorem norm_seqSesquiPairing_le {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q')
    (lam : MixedSeqSpace Φ ε k α γ p q) :
    ‖seqSesquiPairing α γ (⇑μ) (⇑lam)‖ ≤ ‖μ‖ * ‖lam‖ := by
  rw [← star_mixedSeqDualEquiv_apply hp hq μ lam, norm_star]
  calc ‖mixedSeqDualEquiv hp hq μ lam‖
      ≤ ‖mixedSeqDualEquiv hp hq μ‖ * ‖lam‖ := (mixedSeqDualEquiv hp hq μ).le_opNorm lam
    _ = ‖μ‖ * ‖lam‖ := by rw [(mixedSeqDualEquiv hp hq).norm_map]

/-- **Lemma 4.6** (`\label{lem:dualsmallspaces}`, `eq:smallpairing`, ll. 769–775):
for $1 < p, q < \infty$ with Hölder conjugates $p', q'$, every bounded $\mathbb{C}$-linear
functional $T \in (\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+))^*$ is uniquely represented by
$\mu \in \ell^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+)$ via
$\overline{T(\lambda)} = \langle \mu, \lambda \rangle =
\sum_{(j,l) \in \mathbb{Z} \times \mathbb{Z}} \mu_{l,j} \overline{\lambda_{l,j}}
2^{\gamma j (\alpha + 2)}$. -/
theorem exists_unique_seqDual_repr {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (T : StrongDual ℂ (MixedSeqSpace Φ ε k α γ p q)) :
    ∃! μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q',
      ∀ lam : MixedSeqSpace Φ ε k α γ p q,
        star (T lam) = seqSesquiPairing α γ (⇑μ) (⇑lam) := by
  let e := mixedSeqDualEquiv (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) hp hq
  refine ⟨e.symm T, fun lam ↦ ?_, fun μ' hμ' ↦ ?_⟩
  · rw [← star_mixedSeqDualEquiv_apply hp hq (e.symm T) lam, LinearIsometryEquiv.apply_symm_apply]
  · apply e.injective
    ext lam
    apply star_injective
    rw [star_mixedSeqDualEquiv_apply hp hq μ' lam, LinearIsometryEquiv.apply_symm_apply]
    exact (hμ' lam).symm

/-- Reindex a sequence space element along an equality `k₁ = k₂` of weight exponents. -/
def seqCastSpace {Φ : ℝ → ℝ} {ε : Bool × Bool} {k₁ k₂ α γ p q : ℝ} (hk : k₁ = k₂)
    (lam : MixedSeqSpace Φ ε k₁ α γ p q) : MixedSeqSpace Φ ε k₂ α γ p q :=
  have hmeas : seqVerticalMeasure Φ ε k₂ α γ p q = seqVerticalMeasure Φ ε k₁ α γ p q := by rw [hk]
  MemMixedSeq.toMixedSeq (Φ := Φ) (ε := ε) (k := k₂) (α := α) (γ := γ) (p := p) (q := q)
    ((memMixedSeq_iff Φ ε k₂ α γ p q (⇑lam)).2 (by
      rw [eMixedSeqNorm_def, hmeas, ← eMixedSeqNorm_def]; exact lam.prop))

@[simp]
theorem seqCastSpace_apply {Φ : ℝ → ℝ} {ε : Bool × Bool} {k₁ k₂ α γ p q : ℝ} (hk : k₁ = k₂)
    (lam : MixedSeqSpace Φ ε k₁ α γ p q) (jl : ℤ × ℤ) :
    (seqCastSpace hk lam) jl = lam jl :=
  coeFn_toMixedSeq _ jl

@[simp]
theorem norm_seqCastSpace {Φ : ℝ → ℝ} {ε : Bool × Bool} {k₁ k₂ α γ p q : ℝ}
    (hk : k₁ = k₂) (lam : MixedSeqSpace Φ ε k₁ α γ p q) :
    ‖seqCastSpace hk lam‖ = ‖lam‖ := by
  rw [seqCastSpace, norm_toMixedSeq, eMixedSeqNorm_def]
  subst hk
  rfl

/-- Symmetric dual identification
$\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+) \simeq_{\mathbb{C}}^*
(\ell^{p',q'}_{\omega^{k(1-q')},\alpha}(\mathbb{C}_+))^*$ obtained by applying
`mixedSeqDualEquiv` to the conjugate pair `(p', q')`. -/
def mixedSeqDualRightEquiv {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    MixedSeqSpace Φ ε k α γ p q ≃ₗᵢ⋆[ℂ]
      StrongDual ℂ (MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q') := by
  have hk : k = (k * (1 - q')) * (1 - q) := (mul_one_sub_mul_one_sub_eq_self hq k).symm
  let castIso : MixedSeqSpace Φ ε k α γ p q ≃ₗᵢ[ℂ]
      MixedSeqSpace Φ ε ((k * (1 - q')) * (1 - q)) α γ p q :=
    { toLinearEquiv :=
      { toFun := seqCastSpace hk
        invFun := seqCastSpace hk.symm
        left_inv := fun lam ↦ by apply mixedSeqSpace_ext; intro jl; simp
        right_inv := fun lam' ↦ by apply mixedSeqSpace_ext; intro jl; simp
        map_add' := fun lam₁ lam₂ ↦ by
          apply mixedSeqSpace_ext; intro jl
          have h1 : (⇑(lam₁ + lam₂) : ℤ × ℤ → ℂ) jl =
              (⇑lam₁ : ℤ × ℤ → ℂ) jl + (⇑lam₂ : ℤ × ℤ → ℂ) jl :=
            (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_add lam₁ lam₂)) jl
          have h2 : (⇑(seqCastSpace hk lam₁ + seqCastSpace hk lam₂) : ℤ × ℤ → ℂ) jl =
              (⇑lam₁ : ℤ × ℤ → ℂ) jl + (⇑lam₂ : ℤ × ℤ → ℂ) jl := by
            rw [(ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_add _ _)) jl]
            simp
          rw [seqCastSpace_apply, h1, h2]
        map_smul' := fun c lam ↦ by
          apply mixedSeqSpace_ext; intro jl
          have h1 : (⇑(c • lam) : ℤ × ℤ → ℂ) jl = c • (⇑lam : ℤ × ℤ → ℂ) jl :=
            (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_smul c lam)) jl
          have h2 : (⇑(c • seqCastSpace hk lam) : ℤ × ℤ → ℂ) jl =
              c • (⇑lam : ℤ × ℤ → ℂ) jl := by
            rw [(ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_smul _ _)) jl]
            simp
          rw [RingHom.id_apply, seqCastSpace_apply, h1, h2] }
      norm_map' := fun lam ↦ norm_seqCastSpace hk lam }
  exact castIso.trans (mixedSeqDualEquiv hp.symm hq.symm)

end SequenceDuality

end
end Papers.arxiv_2401_02507
