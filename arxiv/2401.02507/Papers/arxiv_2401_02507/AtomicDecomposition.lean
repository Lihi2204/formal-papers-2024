module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanDuality
public import Papers.arxiv_2401_02507.SamplingRestriction
public import Papers.arxiv_2401_02507.SamplingTheorem
public import Papers.arxiv_2401_02507.WeightedMixedSeq

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Papers.arxiv_2401_02507.BergmanDualSpace
/-!
# Atomic Decomposition of Weighted Mixed-Norm Bergman Spaces (`thm:atomicdecomp`)

Formalization of the atomic decomposition theorem (`\label{thm:atomicdecomp}`, Subsection 4.3.2)
from Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, *Boundedness of the Bergman projection
on some weighted mixed norm Lebesgue spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`, ll. 778–842).

## Main declarations

* `bergmanAtom`:
  the normalized Bergman atom $a_{l,j}(z) = 2^{\gamma j(\alpha + 2)} K_\alpha(z, z_{l,j})$ on
  $\mathbb{C}_+$ (`l. 815`).
* `exists_norm_bergmanAtom_equiv`:
  two-sided norm comparability $\|a_{l,j}\|_{A^{p,q}_{\omega^k,\alpha}} \simeq
  (\omega(2^{\gamma j})^k 2^{\gamma j(\alpha + 1 + q/p)})^{1/q}$ uniformly in $l, j \in \mathbb{Z}$.
* `bergmanHoloRep`, `samplingRestriction`, `exists_pos_norm_le_norm_samplingRestriction`:
  canonical holomorphic representative extraction, the bounded sampling restriction operator
  $R \colon A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+) \to \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
  (`ll. 810–812`), and its lower coercivity bound for small $\delta$ (`l. 832`).
* `atomicSynthesis`, `atomicSynthesis_apply`, `hasSum_atomicSynthesis`:
  the bounded $\mathbb{C}$-linear atomic synthesis operator
  $S \colon \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+) \to A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
  pointwise series formula, and unconditional norm convergence (`ll. 781–790, 815–825`).
* `exists_atomic_decomp`:
  existence of bounded atomic decompositions $F = \sum_{l,j} \lambda_{l,j} a_{l,j}$ with
  $\|\lambda\|_{\ell^{p,q}_{\omega^k,\alpha}} \le C' \|F\|_{A^{p,q}_{\omega^k,\alpha}}$ for
  sufficiently small $\delta > 0$ (`ll. 792–798, 827–842`).
* `exists_counterexample_atomicdecomp_unnormalized`:
  counterexample at $\alpha = 0, p = 2, q = 3, k = 0$ demonstrating divergence of the un-normalized
  series with exponent $\gamma j(\alpha + 1 + q/p)$ written in the compiled theorem statement
  (`ll. 782, 787`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`, ll. 778–842):
* `\label{thm:atomicdecomp}` (`ll. 778–842`).

## Formalization Notes

In `main.tex` (`arXiv:2401.02507v1`, lines 782 and 787), the theorem
statement writes the atom scaling $2^{\gamma j(\alpha + 1 + q/p)} K_\alpha(z, z_{l,j})$ and writes
$|F(z_{l,j})|^p$ in place of $|\lambda_{l,j}|^p$ in `eq:ineqatomdecomp` /
`eq:reverseineqatomdecomp`, whereas the proof (`ll. 815–825`) computes the adjoint $R^*$ of the
sampling operator under `eq:smallpairing`, yielding the canonical atom normalization
$2^{\gamma j(\alpha + 2)} K_\alpha(z, z_{l,j})$ with sequence norm $\|\lambda\|$. When $q \ne p$,
$2^{\gamma j(\alpha + 1 + q/p)} = 2^{\gamma j(\alpha + 2)} 2^{\gamma j(q/p - 1)}$ is unbounded in
$j \in \mathbb{Z}$; `exists_counterexample_atomicdecomp_unnormalized` exhibits $\lambda \in
\ell^{2,3}_{1,0}$ whose un-normalized terms are unbounded in $A^{2,3}_0(\mathbb{C}_+)$.
-/

public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Atomic Synthesis Operator and Surjective Atomic Decomposition (`thm:atomicdecomp`) -/

section AtomicDecomposition

private def bergmanCastSpace {Φ : ℝ → ℝ} {ε : Bool × Bool} {k₁ k₂ α p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] (hk : k₁ = k₂) :
    MixedBergmanSpace (omegaWeight Φ ε k₁) α p q ≃ₗᵢ[ℂ]
      MixedBergmanSpace (omegaWeight Φ ε k₂) α p q := by
  subst hk
  exact LinearIsometryEquiv.refl ℂ _

private lemma bergmanCastSpace_symm_apply {Φ : ℝ → ℝ} {ε : Bool × Bool}
    {k₁ k₂ α p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    (hk : k₁ = k₂) (F : MixedBergmanSpace (omegaWeight Φ ε k₂) α p q) :
    (bergmanCastSpace hk).symm F = bergmanCastSpace hk.symm F := by
  subst hk; rfl

private lemma bergmanCastSpace_toMixedBergman {Φ : ℝ → ℝ} {ε : Bool × Bool}
    {k₁ k₂ α p q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    (hk : k₁ = k₂) {f : ℂ → ℂ}
    (hf₁ : MemMixedBergman (omegaWeight Φ ε k₁) α p q f)
    (hf₂ : MemMixedBergman (omegaWeight Φ ε k₂) α p q f) :
    bergmanCastSpace hk hf₁.toMixedBergman = hf₂.toMixedBergman := by
  subst hk; rfl

private lemma mixedSeqDualRightEquiv_apply {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p p' q q' : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (lam : MixedSeqSpace Φ ε k α γ p q)
    (μ : MixedSeqSpace Φ ε (k * (1 - q')) α γ p' q') :
    mixedSeqDualRightEquiv hp hq lam μ = star (seqSesquiPairing α γ (⇑lam) (⇑μ)) := by
  have hk : k = (k * (1 - q')) * (1 - q) := (mul_one_sub_mul_one_sub_eq_self hq k).symm
  have h1 : mixedSeqDualRightEquiv hp hq lam =
      mixedSeqDualEquiv hp.symm hq.symm (seqCastSpace hk lam) := rfl
  rw [h1, mixedSeqDualEquiv_apply hp.symm hq.symm]
  congr 2
  ext jl
  exact seqCastSpace_apply hk lam jl

private lemma bergmanHoloRep_toMixedBergman_eq_self
    {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α p q : ℝ}
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q) :
    (memMixedBergman_bergmanHoloRep F).toMixedBergman = F := by
  refine Subtype.ext (MeasureTheory.MixedLp.ext ?_)
  filter_upwards [(memMixedBergman_bergmanHoloRep F).2.coeFn_toMixedLp,
    ae_eq_bergmanHoloRep F] with yx h1 h2
  exact h1.trans h2.symm

/-- The bounded $\mathbb{C}$-linear atomic synthesis operator
$S \colon \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+) \to A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
mapping $\{\lambda_{l,j}\}$ to $\sum_{l,j \in \mathbb{Z}} \lambda_{l,j} a_{l,j}$ (`ll. 815–825`). -/
def atomicSynthesis {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p p' q q' δ γ : ℝ} (hα : -1 < α)
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    MixedSeqSpace Φ ε k α γ p q →L[ℂ] MixedBergmanSpace (omegaWeight Φ ε k) α p q :=
  let R' := samplingRestriction hΦ hα hp.symm.lt hq.symm.lt hδ₀ hδ₁ hγ_min hγ_max ε (k * (1 - q'))
  let eSeq := mixedSeqDualRightEquiv (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) hp hq
  let eBerg := bergmanDualEquiv hΦ hα hp.symm hq.symm ε (k * (1 - q'))
  let hk : (k * (1 - q')) * (1 - q) = k := mul_one_sub_mul_one_sub_eq_self hq k
  let C_B : ℝ := Classical.choose
    (exists_pos_norm_le_norm_bergmanDualEquiv hΦ hα hp.symm hq.symm ε (k * (1 - q')))
  have hCB : 0 < C_B ∧ ∀ g, ‖g‖ ≤ C_B * ‖eBerg g‖ :=
    Classical.choose_spec
      (exists_pos_norm_le_norm_bergmanDualEquiv hΦ hα hp.symm hq.symm ε (k * (1 - q')))
  let toLin : MixedSeqSpace Φ ε k α γ p q →ₗ[ℂ] MixedBergmanSpace (omegaWeight Φ ε k) α p q :=
    { toFun := fun lam ↦ bergmanCastSpace hk (eBerg.symm ((eSeq lam).comp R'))
      map_add' := fun lam₁ lam₂ ↦ by
        rw [map_add, ContinuousLinearMap.add_comp, map_add, map_add]
      map_smul' := fun c lam ↦ by
        rw [map_smulₛₗ, ContinuousLinearMap.smul_comp, map_smulₛₗ, starRingEnd_self_apply,
          map_smul, RingHom.id_apply] }
  toLin.mkContinuous (C_B * ‖R'‖) fun lam ↦ by
    let g_res : MixedBergmanSpace (omegaWeight Φ ε ((k * (1 - q')) * (1 - q))) α p q :=
      eBerg.symm ((eSeq lam).comp R')
    change ‖bergmanCastSpace hk g_res‖ ≤ (C_B * ‖R'‖) * ‖lam‖
    rw [LinearIsometryEquiv.norm_map]
    calc ‖g_res‖
        ≤ C_B * ‖eBerg g_res‖ := hCB.2 g_res
      _ = C_B * ‖(eSeq lam).comp R'‖ := by rw [eBerg.apply_symm_apply]
      _ ≤ C_B * (‖eSeq lam‖ * ‖R'‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hCB.1.le
      _ = (C_B * ‖R'‖) * ‖lam‖ := by rw [eSeq.norm_map]; ring

/-- Pointwise series formula for `atomicSynthesis` at every $z \in \mathbb{C}_+$ (`l. 823`). -/
theorem atomicSynthesis_apply {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p p' q q' δ γ : ℝ} (hα : -1 < α)
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (lam : MixedSeqSpace Φ ε k α γ p q)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    HasSum (fun jl : ℤ × ℤ ↦ lam jl * bergmanAtom α δ γ jl.2 jl.1 z)
      (bergmanHoloRep (atomicSynthesis hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k lam) z) := by
  let F := atomicSynthesis hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k lam
  let R' := samplingRestriction hΦ hα hp.symm.lt hq.symm.lt hδ₀ hδ₁ hγ_min hγ_max ε (k * (1 - q'))
  let eSeq := mixedSeqDualRightEquiv (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) hp hq
  let eBerg := bergmanDualEquiv hΦ hα hp.symm hq.symm ε (k * (1 - q'))
  let hk : (k * (1 - q')) * (1 - q) = k := mul_one_sub_mul_one_sub_eq_self hq k
  have hq'_param : α + 1 < q' * (α + 1) := by nlinarith [hq.symm.lt]
  have hq_param : α + 1 < q * (α + 1) := by nlinarith [hq.lt]
  let g₀ : ℂ → ℂ := fun w ↦ bergmanKernel α w z
  have hg₀ : MemMixedBergman (omegaWeight Φ ε (k * (1 - q'))) α p' q' g₀ :=
    memMixedBergman_bergmanKernel hΦ hα hα hp hq ε k hq'_param hz
  let G := hg₀.toMixedBergman
  have hF_rep : MemMixedBergman (omegaWeight Φ ε k) α p q (bergmanHoloRep F) :=
    memMixedBergman_bergmanHoloRep F
  have hF_cast : MemMixedBergman (omegaWeight Φ ε ((k * (1 - q')) * (1 - q))) α p q
      (bergmanHoloRep F) := by
    rwa [hk]
  have hcast_F : bergmanCastSpace hk.symm F = hF_cast.toMixedBergman := by
    calc bergmanCastSpace hk.symm F
        = bergmanCastSpace hk.symm hF_rep.toMixedBergman :=
          congr_arg (bergmanCastSpace hk.symm) (bergmanHoloRep_toMixedBergman_eq_self F).symm
      _ = hF_cast.toMixedBergman := bergmanCastSpace_toMixedBergman hk.symm hF_rep hF_cast
  have hcast_eq : bergmanCastSpace hk.symm F = eBerg.symm ((eSeq lam).comp R') := by
    have hdef : F = bergmanCastSpace hk (eBerg.symm ((eSeq lam).comp R')) := rfl
    rw [hdef, ← bergmanCastSpace_symm_apply hk]
    exact (bergmanCastSpace hk).symm_apply_apply _
  have heval : eBerg (bergmanCastSpace hk.symm F) G = eSeq lam (R' G) := by
    rw [hcast_eq, eBerg.apply_symm_apply]
    rfl
  have hlhs : eBerg (bergmanCastSpace hk.symm F) G = star (bergmanHoloRep F z) := by
    calc eBerg (bergmanCastSpace hk.symm F) G
        = eBerg hF_cast.toMixedBergman G := congr_arg (fun x ↦ eBerg x G) hcast_F
      _ = bergmanPairing α g₀ (bergmanHoloRep F) :=
          bergmanDualEquiv_apply hΦ hα hp.symm hq.symm ε (k * (1 - q')) hg₀ hF_cast
      _ = star (bergmanHoloRep F z) := by
          have hU_meas : MeasurableSet UpperHalfPlane.upperHalfPlaneSet :=
            (isOpen_lt continuous_const Complex.continuous_im).measurableSet
          have h1 : bergmanPairing α g₀ (bergmanHoloRep F) =
              star (bergmanProj α (bergmanHoloRep F) z) := by
            rw [bergmanPairing_def, bergmanProj_def, Complex.star_def, ← integral_conj]
            refine setIntegral_congr_fun hU_meas fun w hw ↦ ?_
            rw [← Complex.star_def, star_mul, star_mul, star_bergmanKernel_uhp α hw hz,
              Complex.star_def, Complex.conj_ofReal]
            ring
          rw [bergmanProj_eq_self_all_k hΦ hα hα hp.lt.le hq.lt.le ε k hq_param hF_rep hz] at h1
          exact h1
  have hrhs : eSeq lam (R' G) = star (seqSesquiPairing α γ (⇑lam) (⇑(R' G))) :=
    mixedSeqDualRightEquiv_apply hp hq lam (R' G)
  have hF_z : bergmanHoloRep F z = seqSesquiPairing α γ (⇑lam) (⇑(R' G)) :=
    star_injective (hlhs.symm.trans (heval.trans hrhs))
  have hsum_seq : Summable (fun jl : ℤ × ℤ ↦
      (seqCastSpace hk.symm lam : ℤ × ℤ → ℂ) (jl.1, jl.2) *
        star ((R' G : ℤ × ℤ → ℂ) (jl.1, jl.2)) *
        ((2 ^ (γ * (jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ)) :=
    summable_seqSesquiPairing hp.symm hq.symm (seqCastSpace hk.symm lam) (R' G)
  have hsum_atom : HasSum (fun jl : ℤ × ℤ ↦
      lam jl * star ((R' G) jl) * ((2 ^ (γ * (jl.1 : ℝ) * (α + 2)) : ℝ) : ℂ))
      (bergmanHoloRep F z) := by
    rw [hF_z, seqSesquiPairing_def]
    refine (hsum_seq.congr fun jl ↦ ?_).hasSum
    rw [seqCastSpace_apply]
  refine hsum_atom.congr_fun fun jl ↦ ?_
  have hG_rep : bergmanHoloRep G (whitneyLattice δ γ jl.2 jl.1) =
      g₀ (whitneyLattice δ γ jl.2 jl.1) := by
    refine bergmanHoloRep_eq_on_uhp hΦ hp.symm.lt hq.symm.lt G hg₀ ?_
      (whitneyLattice_mem_upperHalfPlaneSet δ γ jl.2 jl.1)
    exact hg₀.2.coeFn_toMixedLp
  have hRG : (R' G) jl = bergmanKernel α (whitneyLattice δ γ jl.2 jl.1) z := by
    rw [samplingRestriction_apply, hG_rep]
  rw [hRG, star_bergmanKernel_uhp α hz (whitneyLattice_mem_upperHalfPlaneSet δ γ jl.2 jl.1),
    bergmanAtom_def]
  ring

private lemma summable_ofReal_of_tsum_lt_top {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hsum : (∑' i : ι, ENNReal.ofReal (f i)) < ∞) : Summable f := by
  have hnn : Summable (ENNReal.toNNReal ∘ fun i ↦ ENNReal.ofReal (f i)) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hsum.ne
  have hreal : Summable (fun i : ι ↦ ((ENNReal.toNNReal (ENNReal.ofReal (f i)) : ℝ≥0) : ℝ)) :=
    NNReal.summable_coe.mpr hnn
  exact hreal.congr fun i ↦ Real.coe_toNNReal (f i) (hf i)

private def singleSeq {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    (hp : 1 < p) (hq : 1 < q) (jl₀ : ℤ × ℤ) (c : ℂ) :
    MixedSeqSpace Φ ε k α γ p q :=
  MemMixedSeq.toMixedSeq (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) (p := p) (q := q)
    ((memMixedSeq_iff Φ ε k α γ p q (fun jl : ℤ × ℤ ↦ if jl = jl₀ then c else 0)).2 (by
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hq0 : 0 < q := zero_lt_one.trans hq
      rw [eMixedSeqNorm_eq_tsum hp0 hq0]
      refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) ?_
      have hinner : ∀ j : ℤ,
          (∑' l : ℤ, ‖(if (j, l) = jl₀ then c else (0 : ℂ))‖ₑ ^ p) ^ (q / p) *
            ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) =
          if j = jl₀.1 then
            (‖c‖ₑ ^ p) ^ (q / p) * ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q jl₀.1)
          else 0 := by
        intro j
        by_cases hj : j = jl₀.1
        · subst hj
          have hl : (∑' l : ℤ, ‖(if (jl₀.1, l) = jl₀ then c else (0 : ℂ))‖ₑ ^ p) =
              ‖c‖ₑ ^ p := by
            rw [tsum_eq_single jl₀.2]
            · simp [Prod.mk.eta]
            · intro l hl
              have hne : (jl₀.1, l) ≠ jl₀ := fun h ↦ hl (congr_arg Prod.snd h)
              simp [hne, ENNReal.zero_rpow_of_pos hp0]
          simp [hl]
        · have hl : (∑' l : ℤ, ‖(if (j, l) = jl₀ then c else (0 : ℂ))‖ₑ ^ p) = 0 := by
            have hzero : ∀ l : ℤ, ‖(if (j, l) = jl₀ then c else (0 : ℂ))‖ₑ ^ p = 0 := by
              intro l
              have hne : (j, l) ≠ jl₀ := fun h ↦ hj (congr_arg Prod.fst h)
              simp [hne, ENNReal.zero_rpow_of_pos hp0]
            simp [hzero]
          simp [hj, hl, ENNReal.zero_rpow_of_pos (div_pos hq0 hp0)]
      have hsum_eq :
          (∑' j : ℤ, (∑' l : ℤ, ‖(if (j, l) = jl₀ then c else (0 : ℂ))‖ₑ ^ p) ^ (q / p) *
            ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)) =
          (‖c‖ₑ ^ p) ^ (q / p) * ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q jl₀.1) := by
        rw [tsum_eq_single jl₀.1]
        · rw [hinner jl₀.1]; simp
        · intro j hj
          rw [hinner j]; simp [hj]
      rw [hsum_eq]
      exact (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (div_nonneg hq0.le hp0.le)
          (ENNReal.rpow_lt_top_of_nonneg hp0.le eNorm_lt_top.ne).ne)
        ENNReal.ofReal_lt_top).ne))

private lemma hasSum_singleSeq {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α γ p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hq : 1 < q) (lam : MixedSeqSpace Φ ε k α γ p q) :
    HasSum (fun jl : ℤ × ℤ ↦ singleSeq hp hq jl (lam jl)) lam := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hlam_lt : eMixedSeqNorm Φ ε k α γ p q (⇑lam) < ∞ := lam.prop
  rw [eMixedSeqNorm_eq_tsum hp0 hq0] at hlam_lt
  have houter_lt :
      (∑' j : ℤ, (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
        ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)) < ∞ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hq0)] at hlam_lt
    exact lt_irrefl ∞ hlam_lt
  have hinner_lt : ∀ j : ℤ, (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) < ∞ := by
    intro j
    have hj_le :
        (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
          ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) < ∞ :=
      (le_tsum (f := fun j : ℤ ↦ (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
        ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)) j).trans_lt houter_lt
    have hw_pos : 0 < ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) :=
      ENNReal.ofReal_pos.mpr (seqVerticalWeight_pos Φ ε k α γ p q j)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (div_pos hq0 hp0),
      ENNReal.top_mul hw_pos.ne'] at hj_le
    exact lt_irrefl ∞ hj_le
  have hsum_l : ∀ j : ℤ, Summable (fun l : ℤ ↦ ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
    intro j
    have hc : (fun l : ℤ ↦ ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) =
        fun l : ℤ ↦ ENNReal.ofReal (‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
      ext l; rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
    have hlt := hinner_lt j
    rw [hc] at hlt
    exact summable_ofReal_of_tsum_lt_top (fun _ ↦ by positivity) hlt
  let B : ℤ → ℝ := fun j ↦
    (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) *
      seqVerticalWeight Φ ε k α γ p q j
  have hB_nn : ∀ j : ℤ, 0 ≤ B j := fun j ↦ mul_nonneg
    (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
    (seqVerticalWeight_pos Φ ε k α γ p q j).le
  have hsum_B : Summable B := by
    have hBe : ∀ j : ℤ,
        (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
          ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) = ENNReal.ofReal (B j) := by
      intro j
      have hsnn : 0 ≤ ∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p :=
        tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      have hl : (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) =
          ENNReal.ofReal (∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
        have hc : (fun l : ℤ ↦ ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) =
            fun l : ℤ ↦ ENNReal.ofReal (‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
          ext l; rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        rw [hc, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_l j)]
      rw [hl, ENNReal.ofReal_rpow_of_nonneg hsnn (div_nonneg hq0.le hp0.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hsnn _)]
    simp_rw [hBe] at houter_lt
    exact summable_ofReal_of_tsum_lt_top hB_nn houter_lt
  rw [HasSum, SummationFilter.unconditional_filter, tendsto_iff_norm_sub_tendsto_zero,
    Metric.tendsto_atTop]
  intro ε₀ hε₀
  let δ₀ : ℝ := (ε₀ / 2) ^ q
  have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos (half_pos hε₀) q
  have hJ_exists : ∃ J : Finset ℤ, (∑' j : ℤ, B j) - ∑ j ∈ J, B j < δ₀ / 2 := by
    have ht := Metric.tendsto_atTop.mp hsum_B.hasSum (δ₀ / 2) (half_pos hδ₀)
    obtain ⟨J, hJ⟩ := ht
    refine ⟨J, ?_⟩
    have hle : ∑ j ∈ J, B j ≤ ∑' j : ℤ, B j := hsum_B.sum_le_tsum J fun j _ ↦ hB_nn j
    have hd := hJ J le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hd
    exact hd
  obtain ⟨J, hJ⟩ := hJ_exists
  have hL_exists : ∀ j ∈ J, ∃ L : Finset ℤ,
      (∑' l : ℤ, if l ∈ L then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) *
        seqVerticalWeight Φ ε k α γ p q j < δ₀ / (2 * ((J.card : ℝ) + 1)) := by
    intro j _
    let wj := seqVerticalWeight Φ ε k α γ p q j
    have hwj : 0 < wj := seqVerticalWeight_pos Φ ε k α γ p q j
    let η : ℝ := (δ₀ / (2 * ((J.card : ℝ) + 1) * wj)) ^ (p / q)
    have hη : 0 < η := Real.rpow_pos_of_pos (by positivity) _
    have ht := Metric.tendsto_atTop.mp (hsum_l j).hasSum η hη
    obtain ⟨L, hL⟩ := ht
    refine ⟨L, ?_⟩
    have hsum_split : (∑' l : ℤ, if l ∈ L then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) < η := by
      have h1 := (hsum_l j).sum_add_tsum_compl (s := L)
      have hcompl : (∑' l : ↥(L : Set ℤ)ᶜ, ‖(lam : ℤ × ℤ → ℂ) (j, l.1)‖ ^ p) =
          ∑' l : ℤ, if l ∈ L then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p := by
        rw [tsum_subtype (L : Set ℤ)ᶜ (fun l : ℤ ↦ ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p)]
        refine tsum_congr fun l ↦ ?_
        by_cases hl : l ∈ L
        · simp [hl]
        · simp [hl]
      have hle : ∑ l ∈ L, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p ≤
          ∑' l : ℤ, ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p :=
        (hsum_l j).sum_le_tsum L fun _ _ ↦ by positivity
      have hd := hL L le_rfl
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hd
      linarith
    have htail_nn : 0 ≤ ∑' l : ℤ, if l ∈ L then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p :=
      tsum_nonneg fun l ↦ by split_ifs <;> positivity
    calc (∑' l : ℤ, if l ∈ L then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) * wj
        < η ^ (q / p) * wj :=
          mul_lt_mul_of_pos_right (Real.rpow_lt_rpow htail_nn hsum_split (div_pos hq0 hp0)) hwj
      _ = δ₀ / (2 * ((J.card : ℝ) + 1)) := by
          dsimp [η]
          rw [← Real.rpow_mul (by positivity), div_mul_div_cancel₀ hq0.ne',
            div_self hp0.ne', Real.rpow_one]
          field_simp [hwj.ne']
  choose L hL using hL_exists
  let s₀ : Finset (ℤ × ℤ) :=
    J.attach.biUnion fun j ↦ (L j.1 j.2).image fun l ↦ (j.1, l)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  rw [dist_zero_right]
  set diff : MixedSeqSpace Φ ε k α γ p q := (∑ jl ∈ s, singleSeq hp hq jl (lam jl)) - lam
  have hdiff_val : ∀ jl : ℤ × ℤ,
      (diff : ℤ × ℤ → ℂ) jl = if jl ∈ s then 0 else -(lam : ℤ × ℤ → ℂ) jl := by
    intro jl
    have hsub : (diff : ℤ × ℤ → ℂ) jl =
        ((∑ ab ∈ s, singleSeq hp hq ab (lam ab) : MixedSeqSpace Φ ε k α γ p q) : ℤ × ℤ → ℂ) jl -
          (lam : ℤ × ℤ → ℂ) jl :=
      (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_sub _ _)) jl
    have hsum_s : ∀ t : Finset (ℤ × ℤ),
        ((∑ ab ∈ t, singleSeq hp hq ab (lam ab) : MixedSeqSpace Φ ε k α γ p q) : ℤ × ℤ → ℂ) jl =
          if jl ∈ t then (lam : ℤ × ℤ → ℂ) jl else 0 := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty,
          (ae_prod_seqVerticalMeasure_iff.mp MeasureTheory.MixedLp.coeFn_zero) jl,
          Pi.zero_apply]
        simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha,
          (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_add _ _)) jl,
          Pi.add_apply, ih, singleSeq, coeFn_toMixedSeq]
        by_cases hjla : jl = a
        · subst hjla; simp [ha]
        · simp [hjla]
    rw [hsub, hsum_s s]
    by_cases hjs : jl ∈ s <;> simp [hjs]
  let G : ℤ → ℝ := fun j ↦
    (∑' l : ℤ, if (j, l) ∈ s then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) *
      seqVerticalWeight Φ ε k α γ p q j
  have hG_le_B : ∀ j : ℤ, G j ≤ B j := by
    intro j
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (tsum_nonneg fun l ↦ by split_ifs <;> positivity)
      (Summable.tsum_le_tsum
        (fun l ↦ by
          by_cases h : (j, l) ∈ s
          · simp [h, Real.rpow_nonneg (norm_nonneg _) p]
          · simp [h])
        ((hsum_l j).of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
          (fun l ↦ by by_cases h : (j, l) ∈ s <;> simp [h, Real.rpow_nonneg (norm_nonneg _) p]))
        (hsum_l j))
      (div_nonneg hq0.le hp0.le)) (seqVerticalWeight_pos Φ ε k α γ p q j).le
  have hG_nn : ∀ j : ℤ, 0 ≤ G j := fun j ↦ mul_nonneg
    (Real.rpow_nonneg (tsum_nonneg fun l ↦ by split_ifs <;> positivity) _)
    (seqVerticalWeight_pos Φ ε k α γ p q j).le
  have hsum_G : Summable G := hsum_B.of_nonneg_of_le hG_nn hG_le_B
  have hnorm_q : ‖diff‖ ^ q = ∑' j : ℤ, G j := by
    have hn := norm_mixedSeqSpace_eq_tsum (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) hp0 hq0 diff
    have hsum_l_diff : ∀ j : ℤ,
        Summable (fun l : ℤ ↦ if (j, l) ∈ s then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) :=
      fun j ↦ (hsum_l j).of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
        (fun l ↦ by by_cases h : (j, l) ∈ s <;> simp [h, Real.rpow_nonneg (norm_nonneg _) p])
    have hte : ∀ j : ℤ,
        (∑' l : ℤ, ‖(diff : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
          ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) = ENNReal.ofReal (G j) := by
      intro j
      have hsnn : 0 ≤ ∑' l : ℤ, if (j, l) ∈ s then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p :=
        tsum_nonneg fun l ↦ by split_ifs <;> positivity
      have hl : (∑' l : ℤ, ‖(diff : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) =
          ENNReal.ofReal (∑' l : ℤ, if (j, l) ∈ s then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
        have hc : (fun l : ℤ ↦ ‖(diff : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) =
            fun l : ℤ ↦ ENNReal.ofReal
              (if (j, l) ∈ s then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
          ext l
          rw [hdiff_val (j, l)]
          by_cases hjs : (j, l) ∈ s
          · simp [hjs, ENNReal.zero_rpow_of_pos hp0]
          · simp [hjs, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        rw [hc, ENNReal.ofReal_tsum_of_nonneg (fun l ↦ by split_ifs <;> positivity)
          (hsum_l_diff j)]
      rw [hl, ENNReal.ofReal_rpow_of_nonneg hsnn (div_nonneg hq0.le hp0.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hsnn _)]
    simp_rw [hte] at hn
    rw [← ENNReal.ofReal_tsum_of_nonneg hG_nn hsum_G,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg hG_nn) (one_div_nonneg.mpr hq0.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg (tsum_nonneg hG_nn) _)] at hn
    rw [hn, ← Real.rpow_mul (tsum_nonneg hG_nn), one_div_mul_cancel hq0.ne', Real.rpow_one]
  have hsum_G_lt : ∑' j : ℤ, G j < δ₀ := by
    have hsplitG := hsum_G.sum_add_tsum_compl (s := J)
    have hsplitB := hsum_B.sum_add_tsum_compl (s := J)
    have hcompl_le : (∑' j : ↥(J : Set ℤ)ᶜ, G j.1) ≤ ∑' j : ↥(J : Set ℤ)ᶜ, B j.1 :=
      Summable.tsum_le_tsum (fun j ↦ hG_le_B j.1) (hsum_G.subtype _) (hsum_B.subtype _)
    have hJ_lt : ∑ j ∈ J, G j ≤ (J.card : ℝ) * (δ₀ / (2 * ((J.card : ℝ) + 1))) := by
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans (by
        rw [Finset.sum_const, nsmul_eq_mul])
      have hsub_s : ∀ l : ℤ, l ∈ L j hj → (j, l) ∈ s := by
        intro l hl
        refine hs (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, ?_⟩)
        exact Finset.mem_image.mpr ⟨l, hl, rfl⟩
      have hl_le :
          (∑' l : ℤ, if (j, l) ∈ s then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ≤
            ∑' l : ℤ, if l ∈ L j hj then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p := by
        refine Summable.tsum_le_tsum (fun l ↦ ?_)
          ((hsum_l j).of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
            (fun l ↦ by by_cases h : (j, l) ∈ s <;> simp [h, Real.rpow_nonneg (norm_nonneg _) p]))
          ((hsum_l j).of_nonneg_of_le (fun l ↦ by split_ifs <;> positivity)
            (fun l ↦ by by_cases h : l ∈ L j hj <;> simp [h, Real.rpow_nonneg (norm_nonneg _) p]))
        by_cases hl : l ∈ L j hj
        · simp [hl, hsub_s l hl]
        · by_cases hjs : (j, l) ∈ s <;> simp [hl, hjs, Real.rpow_nonneg (norm_nonneg _) p]
      calc G j ≤ (∑' l : ℤ, if l ∈ L j hj then 0 else ‖(lam : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) *
              seqVerticalWeight Φ ε k α γ p q j :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
              (tsum_nonneg fun l ↦ by split_ifs <;> positivity) hl_le
              (div_nonneg hq0.le hp0.le)) (seqVerticalWeight_pos Φ ε k α γ p q j).le
        _ ≤ δ₀ / (2 * ((J.card : ℝ) + 1)) := (hL j hj).le
    have hcard_lt : (J.card : ℝ) * (δ₀ / (2 * ((J.card : ℝ) + 1))) < δ₀ / 2 := by
      have hpos1 : (0 : ℝ) < (J.card : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hnorm_lt : ‖diff‖ < ε₀ / 2 := by
    have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (norm_nonneg diff) q)
      (hnorm_q.trans_lt hsum_G_lt) (one_div_pos.mpr hq0)
    dsimp [δ₀] at hlt
    rwa [← Real.rpow_mul (norm_nonneg diff), mul_one_div_cancel hq0.ne', Real.rpow_one,
      ← Real.rpow_mul (half_pos hε₀).le, mul_one_div_cancel hq0.ne', Real.rpow_one] at hlt
  have hnorm_half : ‖diff‖ < ε₀ := hnorm_lt.trans (half_lt_self hε₀)
  simpa only [norm_norm] using hnorm_half

/-- **Theorem 4.8(a)** (`\label{thm:atomicdecomp}`, `eq:seriesatom`, `eq:ineqatomdecomp`,
ll. 781–790): for every $\lambda \in \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, the atomic series
$\sum_{l,j \in \mathbb{Z}} \lambda_{l,j} a_{l,j}$ converges unconditionally in
$A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ to `atomicSynthesis ... lam`. -/
theorem hasSum_atomicSynthesis {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p p' q q' δ γ : ℝ} (hα : -1 < α)
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')]
    (lam : MixedSeqSpace Φ ε k α γ p q) :
    HasSum (fun jl : ℤ × ℤ ↦
      lam jl • (memMixedBergman_bergmanAtom hΦ hα hp.lt hq.lt ε k δ γ jl.2 jl.1).toMixedBergman)
      (atomicSynthesis hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k lam) := by
  let S := atomicSynthesis hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
  have hsingle : ∀ jl : ℤ × ℤ,
      S (singleSeq hp.lt hq.lt jl (lam jl)) =
        lam jl •
          (memMixedBergman_bergmanAtom hΦ hα hp.lt hq.lt ε k δ γ jl.2 jl.1).toMixedBergman := by
    intro jl
    let Fjl := S (singleSeq hp.lt hq.lt jl (lam jl))
    let hatom := memMixedBergman_bergmanAtom hΦ hα hp.lt hq.lt ε k δ γ jl.2 jl.1
    let A_jl := lam jl • hatom.toMixedBergman
    have hpt : ∀ {z : ℂ}, z ∈ UpperHalfPlane.upperHalfPlaneSet →
        bergmanHoloRep Fjl z = lam jl * bergmanAtom α δ γ jl.2 jl.1 z := by
      intro z hz
      have hs := atomicSynthesis_apply hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
        (singleSeq hp.lt hq.lt jl (lam jl)) hz
      have hterm_eq : (fun ab : ℤ × ℤ ↦
          (singleSeq (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) hp.lt hq.lt jl (lam jl) ab) *
            bergmanAtom α δ γ ab.2 ab.1 z) =
          fun ab : ℤ × ℤ ↦ if ab = jl then lam jl * bergmanAtom α δ γ jl.2 jl.1 z else 0 := by
        ext ab
        by_cases h : ab = jl
        · subst h; simp [singleSeq, coeFn_toMixedSeq]
        · simp [singleSeq, coeFn_toMixedSeq, h]
      have hs1 : HasSum (fun ab : ℤ × ℤ ↦
          (singleSeq (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) hp.lt hq.lt jl (lam jl) ab) *
            bergmanAtom α δ γ ab.2 ab.1 z)
          (lam jl * bergmanAtom α δ γ jl.2 jl.1 z) := by
        rw [hterm_eq]
        simpa using (hasSum_single jl (fun ab hab ↦ by simp [hab])
          (SummationFilter.unconditional (ℤ × ℤ)) :
          HasSum (fun ab : ℤ × ℤ ↦ if ab = jl then lam jl * bergmanAtom α δ γ jl.2 jl.1 z else 0)
            (if jl = jl then lam jl * bergmanAtom α δ γ jl.2 jl.1 z else 0))
      exact hs.unique hs1
    refine Subtype.ext (MeasureTheory.MixedLp.ext ?_)
    have hprod_Ioi : ∀ᵐ yx : ℝ × ℝ ∂((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod volume),
        0 < yx.1 := by
      have : SigmaFinite (uhpVerticalMeasure (omegaWeight Φ ε k) α) :=
        sigmaFinite_uhpVerticalMeasure (omegaWeight Φ ε k) α
      refine ae_iff.mpr (measure_mono_null (t := (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ)
        (fun yx hyx ↦ Set.mk_mem_prod hyx (Set.mem_univ yx.2))
        (by rw [Measure.prod_prod, uhpVerticalMeasure_compl_Ioi, zero_mul]))
    filter_upwards [(memMixedBergman_bergmanHoloRep Fjl).2.coeFn_toMixedLp,
      MeasureTheory.MixedLp.coeFn_smul (lam jl) hatom.toMixedBergman.1,
      hatom.2.coeFn_toMixedLp, hprod_Ioi] with yx h1 h2 h3 hy
    have hFjl_coe : ((Fjl.1 : MeasureTheory.MixedLp ℂ _ _ _ _) : ℝ × ℝ → ℂ) yx =
        ((memMixedBergman_bergmanHoloRep Fjl).toMixedBergman.1 : ℝ × ℝ → ℂ) yx := by
      rw [bergmanHoloRep_toMixedBergman_eq_self Fjl]
    have h1' : ((memMixedBergman_bergmanHoloRep Fjl).toMixedBergman.1 : ℝ × ℝ → ℂ) yx =
        bergmanHoloRep Fjl (uhpCoord yx) := h1
    have h3' : (hatom.toMixedBergman.1 : ℝ × ℝ → ℂ) yx =
        bergmanAtom α δ γ jl.2 jl.1 (uhpCoord yx) := h3
    have hA_coe : (A_jl.1 : ℝ × ℝ → ℂ) yx = (lam jl • hatom.toMixedBergman.1 : _) yx := rfl
    change (Fjl.1 : ℝ × ℝ → ℂ) yx = (A_jl.1 : ℝ × ℝ → ℂ) yx
    rw [hFjl_coe, h1', hA_coe, h2, Pi.smul_apply, h3', smul_eq_mul,
      hpt (uhpCoord_mem_upperHalfPlaneSet hy)]
  simpa only [Function.comp_def, hsingle] using
    (hasSum_singleSeq hp.lt hq.lt lam).map S S.continuous

/-- **Theorem 4.8(a)** (`\label{thm:atomicdecomp}`, `eq:ineqatomdecomp`,
ll. 785–786, 825): for $1 < p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup
\mathscr{U}$, $\omega = \mathcal{T}_\Phi^{\vec{\varepsilon}}$, $k \in \mathbb{R}$,
$0 < \delta < 1$, and $\gamma_{\min}(\delta) < \gamma < \gamma_{\max}(\delta)$, there exists
$C > 0$ such that for every sequence $\lambda \in \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
$$\|S\lambda\|_{A^{p,q}_{\omega^k,\alpha}} \le C \|\lambda\|_{\ell^{p,q}_{\omega^k,\alpha}}.$$ -/
theorem norm_atomicSynthesis_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p p' q q' δ γ : ℝ} (hα : -1 < α)
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    ∃ C : ℝ, 0 < C ∧
      ∀ lam : MixedSeqSpace Φ ε k α γ p q,
        ‖atomicSynthesis hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k lam‖ ≤ C * ‖lam‖ := by
  let S := atomicSynthesis hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
  exact ⟨‖S‖ + 1, by positivity, fun lam ↦
    (S.le_opNorm lam).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg lam))⟩

/-- **Theorem 4.8(b)** (`\label{thm:atomicdecomp}`, `eq:reverseineqatomdecomp`,
ll. 792–798, 827–842): for $1 < p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup
\mathscr{U}$, $\omega = \mathcal{T}_\Phi^{\vec{\varepsilon}}$, and $k \in \mathbb{R}$, there exists
$\delta_0 \in (0, 1)$ such that for all $0 < \delta < \delta_0$ and
$\gamma_{\min}(\delta) < \gamma < \gamma_{\max}(\delta)$, every
$F \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ admits a
sequence $\lambda \in \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ with
`atomicSynthesis ... lam = F` and $\|\lambda\|_{\ell^{p,q}_{\omega^k,\alpha}} \le C'
\|F\|_{A^{p,q}_{\omega^k,\alpha}}$. -/
theorem exists_atomic_decomp {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p p' q q' : ℝ} (hα : -1 < α)
    (hp : p.HolderConjugate p') (hq : q.HolderConjugate q')
    (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    [Fact (1 ≤ ENNReal.ofReal q')] [Fact (1 ≤ ENNReal.ofReal p')] :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ hδ₀_lt1 : δ₀ < 1,
      ∀ {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ_lt : δ < δ₀)
        (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ),
      ∃ C' : ℝ, 0 < C' ∧
        ∀ F : MixedBergmanSpace (omegaWeight Φ ε k) α p q,
          ∃ lam : MixedSeqSpace Φ ε k α γ p q,
            atomicSynthesis hΦ hα hp hq hδ₀ (hδ_lt.trans hδ₀_lt1) hγ_min hγ_max ε k lam = F ∧
              ‖lam‖ ≤ C' * ‖F‖ := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, hcoerc⟩ :=
    exists_pos_norm_le_norm_samplingRestriction hΦ hα hp.symm.lt hq.symm.lt ε (k * (1 - q'))
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, fun {δ γ} hδ₀ hδ_lt hγ_min hγ_max ↦ ?_⟩
  obtain ⟨C₀, hC₀0, hbd⟩ := hcoerc hδ₀ hδ_lt hγ_min hγ_max
  refine ⟨C₀, hC₀0, fun F ↦ ?_⟩
  have hδ₁ : δ < 1 := hδ_lt.trans hδ₀_lt1
  let R' := samplingRestriction hΦ hα hp.symm.lt hq.symm.lt hδ₀ hδ₁ hγ_min hγ_max ε (k * (1 - q'))
  let eSeq := mixedSeqDualRightEquiv (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ) hp hq
  let eBerg := bergmanDualEquiv hΦ hα hp.symm hq.symm ε (k * (1 - q'))
  let hk : (k * (1 - q')) * (1 - q) = k := mul_one_sub_mul_one_sub_eq_self hq k
  let φ : StrongDual ℂ (MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q') :=
    eBerg (bergmanCastSpace hk.symm F)
  have hφ_norm : ‖φ‖ ≤ ‖F‖ :=
    (norm_bergmanDualEquiv_le hΦ hα hp.symm hq.symm ε (k * (1 - q')) _).trans_eq
      ((bergmanCastSpace hk.symm).norm_map F)
  have hR'_inj : Function.Injective R' := by
    intro G₁ G₂ heq
    have h0 : ‖G₁ - G₂‖ ≤ 0 := by
      calc ‖G₁ - G₂‖ ≤ C₀ * ‖R' (G₁ - G₂)‖ := hbd (G₁ - G₂)
        _ = 0 := by rw [map_sub, heq, sub_self, norm_zero, mul_zero]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  let V := LinearMap.range R'.toLinearMap
  let pre : V → MixedBergmanSpace (omegaWeight Φ ε (k * (1 - q'))) α p' q' :=
    fun y ↦ Classical.choose y.2
  have hpre : ∀ y : V, R' (pre y) = y.1 := fun y ↦ Classical.choose_spec y.2
  have hpre_unique : ∀ {y : V} {G}, R' G = y.1 → pre y = G :=
    fun hG ↦ hR'_inj ((hpre _).trans hG.symm)
  let ψ₀Lin : V →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ φ (pre y)
      map_add' := fun y₁ y₂ ↦ by
        have hadd : pre (y₁ + y₂) = pre y₁ + pre y₂ :=
          hpre_unique (by rw [map_add, hpre, hpre]; rfl)
        rw [hadd, map_add]
      map_smul' := fun c y ↦ by
        have hsmul : pre (c • y) = c • pre y :=
          hpre_unique (by rw [map_smul, hpre]; rfl)
        rw [hsmul, map_smul, RingHom.id_apply] }
  let ψ₀ : StrongDual ℂ V :=
    ψ₀Lin.mkContinuous (C₀ * ‖φ‖) fun y ↦ by
      change ‖φ (pre y)‖ ≤ (C₀ * ‖φ‖) * ‖y‖
      have hy_eq : ‖y‖ = ‖y.1‖ := rfl
      calc ‖φ (pre y)‖ ≤ ‖φ‖ * ‖pre y‖ := φ.le_opNorm (pre y)
        _ ≤ ‖φ‖ * (C₀ * ‖R' (pre y)‖) := mul_le_mul_of_nonneg_left (hbd (pre y)) (norm_nonneg φ)
        _ = (C₀ * ‖φ‖) * ‖y‖ := by rw [hpre y, hy_eq]; ring
  obtain ⟨ψ, hψ_ext, hψ_norm⟩ := exists_extension_norm_eq V ψ₀
  refine ⟨eSeq.symm ψ, ?_, ?_⟩
  · have hcomp : (eSeq (eSeq.symm ψ)).comp R' = φ := by
      ext G
      rw [ContinuousLinearMap.comp_apply, eSeq.apply_symm_apply]
      have hmem : R' G ∈ V := ⟨G, rfl⟩
      have h1 := hψ_ext ⟨R' G, hmem⟩
      change ψ (R' G) = φ (pre ⟨R' G, hmem⟩) at h1
      rw [h1, hpre_unique (y := ⟨R' G, hmem⟩) rfl]
    change bergmanCastSpace hk (eBerg.symm ((eSeq (eSeq.symm ψ)).comp R')) = F
    rw [hcomp, eBerg.symm_apply_apply, ← bergmanCastSpace_symm_apply hk]
    exact (bergmanCastSpace hk).apply_symm_apply F
  · calc ‖eSeq.symm ψ‖ = ‖ψ‖ := eSeq.symm.norm_map ψ
      _ = ‖ψ₀‖ := hψ_norm
      _ ≤ C₀ * ‖φ‖ := LinearMap.mkContinuous_norm_le _
          (mul_nonneg hC₀0.le (norm_nonneg φ)) _
      _ ≤ C₀ * ‖F‖ := mul_le_mul_of_nonneg_left hφ_norm hC₀0.le

end AtomicDecomposition

/-! ### 2. Counterexample to the Un-Normalized Scaling in `thm:atomicdecomp` (`ll. 782, 787`) -/

section UnnormalizedCounterexample

/-- The un-normalized Bergman atom $2^{\gamma j(\alpha + 1 + q/p)} K_\alpha(z, z_{l,j})$ written
in the compiled statement of `thm:atomicdecomp` (`ll. 782, 787`). -/
@[expose] def unnormalizedBergmanAtom (α δ γ p q : ℝ) (l j : ℤ) (z : ℂ) : ℂ :=
  ((2 ^ (γ * (j : ℝ) * (α + 1 + q / p)) : ℝ) : ℂ) *
    bergmanKernel α z (whitneyLattice δ γ l j)

theorem unnormalizedBergmanAtom_def (α δ γ p q : ℝ) (l j : ℤ) (z : ℂ) :
    unnormalizedBergmanAtom α δ γ p q l j z =
      ((2 ^ (γ * (j : ℝ) * (α + 1 + q / p)) : ℝ) : ℂ) *
        bergmanKernel α z (whitneyLattice δ γ l j) := rfl

theorem memMixedBergman_unnormalizedBergmanAtom
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p q : ℝ}
    (hα : -1 < α) (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k δ γ : ℝ) (l j : ℤ) :
    MemMixedBergman (omegaWeight Φ ε k) α p q (unnormalizedBergmanAtom α δ γ p q l j) := by
  obtain ⟨_, _, _, _, hker⟩ := exists_eMixedUhNorm_bergmanKernel_equiv hΦ hα hp hq ε k
  have hk := (hker (whitneyLattice_mem_upperHalfPlaneSet δ γ l j)).1
  exact ⟨hk.1.const_mul _, hk.2.smul ((2 ^ (γ * (j : ℝ) * (α + 1 + q / p)) : ℝ) : ℂ)⟩

/-- **Source erratum counterexample (`ll. 782, 787`)**:
At $\alpha = 0$, $p = 2$, $q = 3$ ($q \ne p$), $\Phi(t) = \max(t, 0) \in \mathscr{L} \cup
\mathscr{U}$, $\vec{\varepsilon} = (\mathrm{false}, \mathrm{false})$, $k = 0$, $\delta = 1/2$, and
$\gamma = (\gamma_{\min}(1/2) + \gamma_{\max}(1/2)) / 2$, there exists
$\lambda \in \ell^{2,3}_{\omega^0, 0}(\mathbb{C}_+)$ such that the norms in
$A^{2,3}_{\omega^0, 0}(\mathbb{C}_+)$ of the un-normalized summands
$\lambda_{0,j} \, 2^{\gamma j(\alpha + 1 + q/p)} K_\alpha(\cdot, z_{0,j})$ are unbounded as
$j \to +\infty$. -/
theorem exists_counterexample_atomicdecomp_unnormalized :
    let Φ : ℝ → ℝ := fun t ↦ max t 0
    let ε : Bool × Bool := (false, false)
    let α : ℝ := 0
    let p : ℝ := 2
    let q : ℝ := 3
    let k : ℝ := 0
    let δ : ℝ := 1 / 2
    let γ : ℝ := (gammaMin (1 / 2) + gammaMax (1 / 2)) / 2
    have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    ∃ lam : MixedSeqSpace Φ ε k α γ p q,
      ∀ M : ℝ, ∃ j : ℕ,
        M < ‖(lam ((j : ℤ), 0)) •
          (memMixedBergman_unnormalizedBergmanAtom isAdmissibleGrowth_max_zero
            (by norm_num : (-1 : ℝ) < 0) (by norm_num : (1 : ℝ) < 2)
            (by norm_num : (1 : ℝ) < 3) ε k δ γ 0 (j : ℤ)).toMixedBergman‖ := by
  dsimp only
  let Φ : ℝ → ℝ := fun t ↦ max t 0
  let ε : Bool × Bool := (false, false)
  let α : ℝ := 0
  let p : ℝ := 2
  let q : ℝ := 3
  let k : ℝ := 0
  let δ : ℝ := 1 / 2
  let γ : ℝ := (gammaMin (1 / 2) + gammaMax (1 / 2)) / 2
  have : Fact (1 ≤ ENNReal.ofReal q) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  have hΦ : IsAdmissibleGrowth Φ := isAdmissibleGrowth_max_zero
  have hα : -1 < α := by dsimp [α]; norm_num
  have hp : 1 < p := by dsimp [p]; norm_num
  have hq : 1 < q := by dsimp [q]; norm_num
  have hp0 : 0 < p := by dsimp [p]; norm_num
  have hq0 : 0 < q := by dsimp [q]; norm_num
  have hδ₀ : 0 < δ := by dsimp [δ]; norm_num
  have hδ₁ : δ < 1 := by dsimp [δ]; norm_num
  have hγ_min : gammaMin δ < γ := by
    have hlt := gammaMin_lt_gammaMax hδ₀ hδ₁
    dsimp [γ]; linarith
  have hγ_pos : 0 < γ := (gammaMin_pos hδ₀ hδ₁).trans hγ_min
  let lamRaw : ℤ × ℤ → ℂ := fun jl ↦
    if jl.2 = 0 ∧ 0 ≤ jl.1 then ((2 ^ (-γ * (jl.1 : ℝ) * (7 / 6 : ℝ)) : ℝ) : ℂ) else 0
  have hw_eval : ∀ j : ℤ,
      seqVerticalWeight Φ ε k α γ p q j = (2 : ℝ) ^ (γ * (j : ℝ) * (5 / 2 : ℝ)) := by
    intro j
    rw [seqVerticalWeight_def]
    dsimp [k, α, p, q]
    rw [Real.rpow_zero, one_mul]
    congr 1; ring
  have hlam_mem : MemMixedSeq Φ ε k α γ p q lamRaw := by
    rw [memMixedSeq_iff, eMixedSeqNorm_eq_tsum hp0 hq0]
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) ?_
    have hinner : ∀ j : ℤ,
        (∑' l : ℤ, ‖lamRaw (j, l)‖ₑ ^ p) ^ (q / p) *
          ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) =
        ENNReal.ofReal (if 0 ≤ j then ((2 : ℝ) ^ (-γ)) ^ j.natAbs else 0) := by
      intro j
      have hl_sum : (∑' l : ℤ, ‖lamRaw (j, l)‖ₑ ^ p) = ‖lamRaw (j, 0)‖ₑ ^ p := by
        refine tsum_eq_single (0 : ℤ) fun l hl ↦ ?_
        simp [lamRaw, hl, ENNReal.zero_rpow_of_pos hp0]
      rw [hl_sum, hw_eval j]
      by_cases hj : 0 ≤ j
      · simp only [hj, ↓reduceIte]
        have hval : ‖lamRaw (j, 0)‖ₑ =
            ENNReal.ofReal ((2 : ℝ) ^ (-γ * (j : ℝ) * (7 / 6 : ℝ))) := by
          simp only [lamRaw, hj, and_self, ↓reduceIte, ← ofReal_norm, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
        have hpow_nn : 0 ≤ (2 : ℝ) ^ (-γ * (j : ℝ) * (7 / 6 : ℝ)) :=
          Real.rpow_nonneg zero_le_two _
        have hj_cast : ((j.natAbs : ℕ) : ℝ) = (j : ℝ) := by
          simp [hj]
        rw [hval,
          ENNReal.ofReal_rpow_of_nonneg hpow_nn hp0.le,
          ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hpow_nn _) (div_nonneg hq0.le hp0.le),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Real.rpow_nonneg hpow_nn _) _)]
        congr 1
        rw [← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-γ)) j.natAbs,
          ← Real.rpow_mul zero_le_two, hj_cast]
        congr 1
        dsimp [p, q]; ring_nf
      · simp [lamRaw, hj, ENNReal.zero_rpow_of_pos hp0,
          ENNReal.zero_rpow_of_pos (div_pos hq0 hp0)]
    simp_rw [hinner]
    let r : ℝ := (2 : ℝ) ^ (-γ)
    have hr_nn : 0 ≤ r := Real.rpow_nonneg zero_le_two _
    have hr_lt1 : r < 1 := by
      rw [← Real.rpow_zero 2]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    have hsum_nat : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr_nn hr_lt1
    have hsum_int : Summable (fun j : ℤ ↦ if 0 ≤ j then r ^ j.natAbs else 0) := by
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨?_, ?_⟩
      · refine hsum_nat.congr fun n ↦ ?_
        have hn : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
        simp [hn]
      · refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by simpa using hn
        have hneg : ¬ ((0 : ℤ) ≤ -(n : ℤ)) := by omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ by by_cases hj : 0 ≤ j <;> simp [hj, pow_nonneg hr_nn]) hsum_int]
    exact ENNReal.ofReal_lt_top.ne
  obtain ⟨c₁, _, hc₁, _, hatom⟩ :=
    exists_norm_bergmanAtom_equiv hΦ hα hp hq ε k δ γ
  refine ⟨hlam_mem.toMixedSeq, fun M ↦ ?_⟩
  let b : ℝ := (2 : ℝ) ^ (γ * (1 / 6 : ℝ))
  have hb_gt1 : 1 < b := by
    rw [← Real.rpow_zero 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by positivity)
  have htend : Tendsto (fun j : ℕ ↦ c₁ * b ^ j) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc₁ (tendsto_pow_atTop_atTop_of_one_lt hb_gt1)
  obtain ⟨j, hjM⟩ := (tendsto_atTop.mp htend (max (M + 1) 1)).exists
  refine ⟨j, (lt_of_lt_of_le (by linarith [le_max_left (M + 1) 1]) hjM).trans_le ?_⟩
  have hcoe : (hlam_mem.toMixedSeq : ℤ × ℤ → ℂ) ((j : ℤ), 0) =
      ((2 ^ (-γ * ((j : ℤ) : ℝ) * (7 / 6 : ℝ)) : ℝ) : ℂ) := by
    rw [coeFn_toMixedSeq]
    have hj0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
    simp [lamRaw, hj0]
  have hunnorm_eq : unnormalizedBergmanAtom α δ γ p q 0 (j : ℤ) =
      ((2 ^ (γ * ((j : ℤ) : ℝ) * (1 / 2 : ℝ)) : ℝ) : ℂ) • bergmanAtom α δ γ 0 (j : ℤ) := by
    ext z
    rw [unnormalizedBergmanAtom_def, Pi.smul_apply, smul_eq_mul, bergmanAtom_def, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.rpow_add zero_lt_two]
    congr 3
    dsimp [α, p, q]; ring
  rw [norm_smul, hcoe, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _),
    norm_toMixedBergman, hunnorm_eq, eMixedUhNorm_smul, ENNReal.toReal_mul, toReal_eNorm,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hlo := (hatom 0 (j : ℤ)).1
  rw [hw_eval (j : ℤ)] at hlo
  calc c₁ * b ^ j
      = (2 : ℝ) ^ (-γ * ((j : ℤ) : ℝ) * (7 / 6 : ℝ)) *
          ((2 : ℝ) ^ (γ * ((j : ℤ) : ℝ) * (1 / 2 : ℝ)) *
            (c₁ * ((2 : ℝ) ^ (γ * ((j : ℤ) : ℝ) * (5 / 2 : ℝ))) ^ (1 / q))) := by
        dsimp only [b]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (γ * (1 / 6 : ℝ))) j,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
        have heq1 : (2 : ℝ) ^ (-γ * ((j : ℤ) : ℝ) * (7 / 6 : ℝ)) *
            ((2 : ℝ) ^ (γ * ((j : ℤ) : ℝ) * (1 / 2 : ℝ)) *
              (2 : ℝ) ^ (γ * ((j : ℤ) : ℝ) * (5 / 2 : ℝ) * (1 / q))) =
            (2 : ℝ) ^ (γ * (1 / 6 : ℝ) * (j : ℝ)) := by
          rw [← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
          congr 1; dsimp [q]; push_cast; ring
        calc c₁ * (2 : ℝ) ^ (γ * (1 / 6 : ℝ) * (j : ℝ))
            = c₁ * ((2 : ℝ) ^ (-γ * ((j : ℤ) : ℝ) * (7 / 6 : ℝ)) *
                ((2 : ℝ) ^ (γ * ((j : ℤ) : ℝ) * (1 / 2 : ℝ)) *
                  (2 : ℝ) ^ (γ * ((j : ℤ) : ℝ) * (5 / 2 : ℝ) * (1 / q)))) := by rw [heq1]
          _ = _ := by ring
    _ ≤ (2 : ℝ) ^ (-γ * ((j : ℤ) : ℝ) * (7 / 6 : ℝ)) *
          ((2 : ℝ) ^ (γ * ((j : ℤ) : ℝ) * (1 / 2 : ℝ)) *
            ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q
              (bergmanAtom α δ γ 0 (j : ℤ)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg zero_le_two _))
          (Real.rpow_nonneg zero_le_two _)

end UnnormalizedCounterexample

end
end Papers.arxiv_2401_02507
