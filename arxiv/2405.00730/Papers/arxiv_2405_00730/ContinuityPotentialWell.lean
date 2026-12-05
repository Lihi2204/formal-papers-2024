module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00730.Coercivity

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Translation Continuity of Energy and Continuity of $F(\cdot; V)$

This module formalizes the first two results in the second half of Section 5 (`\label{sec:pm}`)
of *Two-step minimization approach to an $L^\infty$-constrained variational problem with a
generalized potential* (`arXiv:2405.00730`), proved under standard Lean axioms:

1. Translation continuity `tendsto_energy_translate_zero` and
   `tendsto_energy_translate_add_zero`: $\lim_{h \to 0} I(u(\cdot - h); V) = I(u; V)$ for
   $V \in L^\infty(\mathbb{R}) + \mathcal{M}_1(\mathbb{R})$ and $u \in H^1(\mathbb{R})$
   (Lemma `\ref{Lebsgue}`, `\eqref{lemlem}`).
2. Continuity `continuous_firstStepMin_toReal` and `continuous_firstStepMin`:
   $a \mapsto F(a; V)$ is continuous on $\mathbb{R}$ under the standing split-potential condition
   \eqref{V01} (Theorem `\ref{FC0}`).

## Main declarations

* `Papers.«arxiv-2405.00730».tendsto_energy_translate_add_zero`,
  `Papers.«arxiv-2405.00730».tendsto_energy_translate_zero`:
  Lemma `\ref{Lebsgue}` (`\eqref{lemlem}`).
* `Papers.«arxiv-2405.00730».continuous_firstStepMin_toReal`,
  `Papers.«arxiv-2405.00730».continuous_firstStepMin`: Theorem `\ref{FC0}`.

## Source correspondence

* Section 5 (`\label{Lebsgue}`, `\eqref{lemlem}`, `\label{FC0}`, `\eqref{Fah}`) of
  `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

private lemma norm_h1DerivL_realLineTranslate (h : ℝ) (u : H1R) :
    ‖h1DerivL (realLineTranslate h u)‖ ^ 2 = ‖h1DerivL u‖ ^ 2 := by
  rw [← Lp.integral_norm_sq_eq_norm_sq (h1DerivL (realLineTranslate h u)),
    ← Lp.integral_norm_sq_eq_norm_sq (h1DerivL u)]
  have hae : (fun x ↦ ‖(h1DerivL (realLineTranslate h u) : ℝ → ℝ) x‖ ^ 2) =ᵐ[volume]
      fun x ↦ ‖(h1DerivL u : ℝ → ℝ) (x + h)‖ ^ 2 :=
    (h1DerivL_realLineTranslate_ae h u).mono fun x hx ↦ by dsimp only; rw [hx]
  rw [integral_congr_ae hae,
    integral_add_right_eq_self (fun x ↦ ‖(h1DerivL u : ℝ → ℝ) x‖ ^ 2) h]

private lemma tendsto_ofLp_top_realLineTranslate (V₀ : Lp ℝ ⊤ (volume : Measure ℝ)) (u : H1R) :
    Tendsto (fun h : ℝ ↦ (ofLp ⊤ V₀).val (realLineTranslate h u) (realLineTranslate h u))
      (𝓝 0) (𝓝 ((ofLp ⊤ V₀).val u u)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  let T : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun h ↦
    Lp.compMeasurePreserving (· + h) (measurePreserving_add_right volume h) (h1ValueL u)
  have hT_cont : Continuous T :=
    Lp.continuous_compMeasurePreserving_add_right ENNReal.ofNat_ne_top (h1ValueL u)
  have hT0 : T 0 = h1ValueL u := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (h1ValueL u)
      (measurePreserving_add_right volume (0 : ℝ))] with x hx
    simpa [T] using hx
  have hT_tendsto : Tendsto (fun h : ℝ ↦ ‖T h - h1ValueL u‖) (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun h : ℝ ↦ ‖T h - T 0‖) (𝓝 0) (𝓝 ‖T 0 - T 0‖) :=
      ((hT_cont.sub continuous_const).norm.tendsto 0)
    simpa [hT0] using h1
  have hu_mem : MemLp (realLineEval u) 2 volume :=
    (Lp.memLp (h1ValueL u)).ae_eq (h1ValueL_ae_eq_realLineEval u)
  have hu_sq_int : Integrable (fun x ↦ (realLineEval u x) ^ 2) volume :=
    (hu_mem.norm.integrable_sq).congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, sq_abs])
  have hu_sq_eq : ∫ x, (realLineEval u x) ^ 2 = ‖h1ValueL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u)]
    refine integral_congr_ae ((h1ValueL_ae_eq_realLineEval u).mono fun x hx ↦ ?_)
    dsimp only; rw [hx, Real.norm_eq_abs, sq_abs]
  have hbound_lim :
      Tendsto (fun h : ℝ ↦ ‖V₀‖ * (2 * ‖h1ValueL u‖ * ‖T h - h1ValueL u‖)) (𝓝 0) (𝓝 0) := by
    simpa using (hT_tendsto.const_mul (2 * ‖h1ValueL u‖)).const_mul ‖V₀‖
  refine squeeze_zero_norm (fun h ↦ ?_) hbound_lim
  rw [Real.norm_eq_abs, ofLp_apply, ofLp_apply,
    ← integral_sub (integrable_lp_mul_realLineEval V₀ _ _)
      (integrable_lp_mul_realLineEval V₀ _ _)]
  have hsub_eq :
      (∫ x, ((V₀ : ℝ → ℝ) x * realLineEval (realLineTranslate h u) x *
          realLineEval (realLineTranslate h u) x -
        (V₀ : ℝ → ℝ) x * realLineEval u x * realLineEval u x)) =
      ∫ x, (V₀ : ℝ → ℝ) x * (realLineEval u (x + h) ^ 2 - realLineEval u x ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [realLineEval_realLineTranslate]
    ring
  rw [hsub_eq]
  have mp_h := measurePreserving_add_right (volume : Measure ℝ) h
  have hu_shift_mem : MemLp (fun x ↦ realLineEval u (x + h)) 2 volume :=
    hu_mem.comp_measurePreserving mp_h
  let f : ℝ → ℝ := fun x ↦ |realLineEval u (x + h) + realLineEval u x|
  let g : ℝ → ℝ := fun x ↦ |realLineEval u (x + h) - realLineEval u x|
  have hf_mem : MemLp f 2 volume := (hu_shift_mem.add hu_mem).abs
  have hg_mem : MemLp g 2 volume := (hu_shift_mem.sub hu_mem).abs
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem
  have h_shift_int : Integrable (fun x ↦ realLineEval u (x + h) ^ 2) volume :=
    (mp_h.integrable_comp_emb (MeasurableEquiv.addRight h).measurableEmbedding).mpr hu_sq_int
  have hf_sq_le : ∫ x, f x ^ 2 ≤ (2 * ‖h1ValueL u‖) ^ 2 := by
    have hdom : Integrable (fun x ↦ 2 * realLineEval u (x + h) ^ 2 + 2 * realLineEval u x ^ 2)
        volume :=
      (h_shift_int.const_mul 2).add (hu_sq_int.const_mul 2)
    have hpt : ∀ x, f x ^ 2 ≤ 2 * realLineEval u (x + h) ^ 2 + 2 * realLineEval u x ^ 2 :=
      fun x ↦ by
        dsimp only [f]; rw [sq_abs]
        nlinarith [sq_nonneg (realLineEval u (x + h) - realLineEval u x)]
    have hshift_eq : ∫ x, realLineEval u (x + h) ^ 2 = ∫ x, realLineEval u x ^ 2 :=
      integral_add_right_eq_self (fun x ↦ realLineEval u x ^ 2) h
    calc ∫ x, f x ^ 2
        ≤ ∫ x, (2 * realLineEval u (x + h) ^ 2 + 2 * realLineEval u x ^ 2) :=
          integral_mono hf_mem.integrable_sq hdom hpt
      _ = (2 * ∫ x, realLineEval u (x + h) ^ 2) + 2 * ∫ x, realLineEval u x ^ 2 := by
          rw [integral_add (h_shift_int.const_mul 2) (hu_sq_int.const_mul 2),
            integral_const_mul, integral_const_mul]
      _ = (2 * ‖h1ValueL u‖) ^ 2 := by rw [hshift_eq, hu_sq_eq]; ring
  have hg_sq_eq : ∫ x, g x ^ 2 = ‖T h - h1ValueL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (T h - h1ValueL u)]
    refine integral_congr_ae ?_
    have h1 := Lp.coeFn_sub (T h) (h1ValueL u)
    have h2 := Lp.coeFn_compMeasurePreserving (h1ValueL u) mp_h
    have h3 := mp_h.quasiMeasurePreserving.ae (h1ValueL_ae_eq_realLineEval u)
    have h4 := h1ValueL_ae_eq_realLineEval u
    filter_upwards [h1, h2, h3, h4] with x hx1 hx2 hx3 hx4
    dsimp only [T, g] at hx1 hx2 hx3 hx4 ⊢
    rw [hx1, Pi.sub_apply, hx2, Function.comp_apply, hx3, hx4, Real.norm_eq_abs, sq_abs]
  have hfg_le : ∫ x, f x * g x ≤ 2 * ‖h1ValueL u‖ * ‖T h - h1ValueL u‖ := by
    have hsq : (∫ x, f x * g x) ^ 2 ≤ (2 * ‖h1ValueL u‖ * ‖T h - h1ValueL u‖) ^ 2 := by
      calc (∫ x, f x * g x) ^ 2
          ≤ (∫ x, f x ^ 2) * ∫ x, g x ^ 2 := hcs
        _ ≤ (2 * ‖h1ValueL u‖) ^ 2 * ‖T h - h1ValueL u‖ ^ 2 := by
            rw [hg_sq_eq]; gcongr
        _ = (2 * ‖h1ValueL u‖ * ‖T h - h1ValueL u‖) ^ 2 := by ring
    exact (sq_le_sq₀ (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (by positivity)).mp hsq
  have hfg_int : Integrable (fun x ↦ f x * g x) volume := hf_mem.integrable_mul hg_mem
  have hprod_int :
      Integrable (fun x ↦ (V₀ : ℝ → ℝ) x * (realLineEval u (x + h) ^ 2 - realLineEval u x ^ 2))
        volume := by
    refine ((integrable_lp_mul_realLineEval V₀ (realLineTranslate h u)
      (realLineTranslate h u)).sub (integrable_lp_mul_realLineEval V₀ u u)).congr
        (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.sub_apply, realLineEval_realLineTranslate]; ring
  have habs_int :
      |∫ x, (V₀ : ℝ → ℝ) x * (realLineEval u (x + h) ^ 2 - realLineEval u x ^ 2)| ≤
        ∫ x, ‖V₀‖ * (f x * g x) := by
    rw [← Real.norm_eq_abs]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (integral_mono_ae hprod_int.norm (hfg_int.const_mul ‖V₀‖) ?_)
    filter_upwards [Lp.ae_norm_le_norm_top V₀] with x hx
    rw [Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, abs_mul]
    have hdiff : |realLineEval u (x + h) ^ 2 - realLineEval u x ^ 2| = f x * g x := by
      dsimp only [f, g]
      rw [← abs_mul]
      congr 1
      ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hx (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc |∫ x, (V₀ : ℝ → ℝ) x * (realLineEval u (x + h) ^ 2 - realLineEval u x ^ 2)|
      ≤ ∫ x, ‖V₀‖ * (f x * g x) := habs_int
    _ = ‖V₀‖ * ∫ x, f x * g x := integral_const_mul _ _
    _ ≤ ‖V₀‖ * (2 * ‖h1ValueL u‖ * ‖T h - h1ValueL u‖) :=
        mul_le_mul_of_nonneg_left hfg_le (norm_nonneg V₀)

private lemma tendsto_ofSignedMeasure_realLineTranslate (V₁ : SignedMeasureBV) (u : H1R) :
    Tendsto (fun h : ℝ ↦ (ofSignedMeasure V₁).val (realLineTranslate h u)
        (realLineTranslate h u))
      (𝓝 0) (𝓝 ((ofSignedMeasure V₁).val u u)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  have hsqrt_lim : Tendsto (fun h : ℝ ↦ Real.sqrt |h|) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_abs.sqrt.tendsto (0 : ℝ))
  have hbound_lim :
      Tendsto (fun h : ℝ ↦ (Real.sqrt |h| * ‖h1DerivL u‖) * (2 * realLineSupNorm u) * ‖V₁‖)
        (𝓝 0) (𝓝 0) := by
    simpa using ((hsqrt_lim.mul_const ‖h1DerivL u‖).mul_const (2 * realLineSupNorm u)).mul_const
      ‖V₁‖
  refine squeeze_zero_norm (fun h ↦ ?_) hbound_lim
  let v : H1R := realLineTranslate h u
  have hbilin : (ofSignedMeasure V₁).val v v - (ofSignedMeasure V₁).val u u =
      (ofSignedMeasure V₁).val (v - u) (v + u) := by
    have hsymm : (ofSignedMeasure V₁).val u v = (ofSignedMeasure V₁).val v u :=
      PotentialSpace.symm (ofSignedMeasure V₁) u v
    simp only [map_sub, map_add, sub_apply]
    linarith
  have hsup_sub : realLineSupNorm (v - u) ≤ Real.sqrt |h| * ‖h1DerivL u‖ := by
    rw [realLineSupNorm_le_iff]
    intro x
    rw [realLineEval_sub, realLineEval_realLineTranslate]
    simpa only [add_sub_cancel_left] using abs_realLineEval_sub_le u x (x + h)
  have hsup_add : realLineSupNorm (v + u) ≤ 2 * realLineSupNorm u := by
    rw [realLineSupNorm_le_iff]
    intro x
    rw [realLineEval_add, realLineEval_realLineTranslate]
    calc |realLineEval u (x + h) + realLineEval u x|
        ≤ |realLineEval u (x + h)| + |realLineEval u x| := abs_add_le _ _
      _ ≤ realLineSupNorm u + realLineSupNorm u :=
          add_le_add (abs_realLineEval_le_realLineSupNorm u (x + h))
            (abs_realLineEval_le_realLineSupNorm u x)
      _ = 2 * realLineSupNorm u := by ring
  rw [Real.norm_eq_abs, hbilin]
  refine (abs_ofSignedMeasure_apply_le V₁ (v - u) (v + u)).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hsup_sub hsup_add (realLineSupNorm_nonneg _) (by positivity))
    (norm_nonneg V₁)

/-- Translation continuity of energy for $V \in L^\infty(\mathbb{R}) + \mathcal{M}_1(\mathbb{R})$
and $u \in H^1(\mathbb{R})$: $\lim_{h \to 0} I(u(\cdot + h); V) = I(u; V)$. -/
theorem tendsto_energy_translate_add_zero {V : PotentialSpace}
    (hV : InLInftyPlusSignedMeasure V) (u : H1R) :
    Tendsto (fun h : ℝ ↦ energy (realLineTranslate h u) V) (𝓝 0) (𝓝 (energy u V)) := by
  obtain ⟨V₀, V₁, rfl⟩ := (inLInftyPlusSignedMeasure_def V).mp hV
  have heq : ∀ h : ℝ, energy (realLineTranslate h u) (ofLp ⊤ V₀ + ofSignedMeasure V₁) =
      ‖h1DerivL u‖ ^ 2 + (ofLp ⊤ V₀).val (realLineTranslate h u) (realLineTranslate h u) +
        (ofSignedMeasure V₁).val (realLineTranslate h u) (realLineTranslate h u) := fun h ↦ by
    simp only [energy_def, PotentialSpace.add_apply, norm_h1DerivL_realLineTranslate]
    ring
  simp_rw [heq]
  have hlim : Tendsto
      (fun h : ℝ ↦ ‖h1DerivL u‖ ^ 2 +
        (ofLp ⊤ V₀).val (realLineTranslate h u) (realLineTranslate h u) +
        (ofSignedMeasure V₁).val (realLineTranslate h u) (realLineTranslate h u))
      (𝓝 0) (𝓝 (‖h1DerivL u‖ ^ 2 + (ofLp ⊤ V₀).val u u + (ofSignedMeasure V₁).val u u)) :=
    (tendsto_const_nhds.add (tendsto_ofLp_top_realLineTranslate V₀ u)).add
      (tendsto_ofSignedMeasure_realLineTranslate V₁ u)
  simpa only [energy_def, PotentialSpace.add_apply, add_assoc] using hlim

/-- Lemma `\ref{Lebsgue}`, `\eqref{lemlem}`: for
$V \in L^\infty(\mathbb{R}) + \mathcal{M}_1(\mathbb{R})$ and $u \in H^1(\mathbb{R})$,
$\lim_{h \to 0} I(u(\cdot - h); V) = I(u; V)$. -/
theorem tendsto_energy_translate_zero {V : PotentialSpace}
    (hV : InLInftyPlusSignedMeasure V) (u : H1R) :
    Tendsto (fun h : ℝ ↦ energy (realLineTranslate (-h) u) V) (𝓝 0) (𝓝 (energy u V)) :=
  (tendsto_energy_translate_add_zero hV u).comp (by simpa using continuous_neg.tendsto (0 : ℝ))

private lemma isSplitPotential_mem_inLInftyPlusSignedMeasure {V : PotentialSpace}
    (hV : IsSplitPotential V) : InLInftyPlusSignedMeasure V := by
  obtain ⟨V₀, V₁, _, rfl⟩ := isSplitPotential_iff.mp hV
  rw [inLInftyPlusSignedMeasure_def]
  exact ⟨V₀, V₁, rfl⟩

private lemma realLineTranslate_mem_constraintSet {a a' : ℝ} {u : H1R}
    (hu : u ∈ constraintSet a) : realLineTranslate (a - a') u ∈ constraintSet a' := by
  rw [mem_constraintSet_iff] at hu ⊢
  refine ⟨?_, ?_⟩
  · rw [realLineEval_realLineTranslate]
    simpa [add_sub_cancel] using hu.1
  · rw [realLineSupNorm_realLineTranslate, hu.2]

/-- Theorem `\ref{FC0}` (real-valued form): under the standing split-potential condition
\eqref{V01}, $a \mapsto F(a; V)$ is continuous on $\mathbb{R}$. -/
theorem continuous_firstStepMin_toReal {V : PotentialSpace} (hV : IsSplitPotential V) :
    Continuous (fun a : ℝ ↦ (firstStepMin a V).toReal) := by
  rw [continuous_iff_seqContinuous]
  intro s a hs
  let F : ℝ → ℝ := fun x ↦ (firstStepMin x V).toReal
  change Tendsto (fun n ↦ F (s n)) atTop (𝓝 (F a))
  obtain ⟨u_a, hu_a_mem, hu_a_eq, _⟩ := exists_firstStepMin_attained hV a
  have hFa_eq : F a = energy u_a V := by dsimp only [F]; rw [hu_a_eq, EReal.toReal_coe]
  have h_ex : ∀ n : ℕ, ∃ u_n ∈ constraintSet (s n),
      firstStepMin (s n) V = (energy u_n V : EReal) := fun n ↦ by
    obtain ⟨u_n, hu_n_mem, hu_n_eq, _⟩ := exists_firstStepMin_attained hV (s n)
    exact ⟨u_n, hu_n_mem, hu_n_eq⟩
  choose u hu_mem hu_eq using h_ex
  have hFn_eq : ∀ n : ℕ, F (s n) = energy (u n) V := fun n ↦ by
    dsimp only [F]; rw [hu_eq n, EReal.toReal_coe]
  let u_tilde : ℕ → H1R := fun n ↦ realLineTranslate (a - s n) u_a
  have hutilde_mem : ∀ n : ℕ, u_tilde n ∈ constraintSet (s n) := fun n ↦
    realLineTranslate_mem_constraintSet hu_a_mem
  have hFn_le_utilde : ∀ n : ℕ, F (s n) ≤ energy (u_tilde n) V := fun n ↦ by
    rw [hFn_eq n, ← EReal.coe_le_coe_iff, ← hu_eq n]
    exact firstStepMin_le_energy (hutilde_mem n) V
  have hutilde_lim : Tendsto (fun n ↦ energy (u_tilde n) V) atTop (𝓝 (F a)) := by
    rw [hFa_eq]
    have hdiff_lim : Tendsto (fun n ↦ a - s n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := a)).sub hs
    exact (tendsto_energy_translate_add_zero (isSplitPotential_mem_inLInftyPlusSignedMeasure hV)
      u_a).comp hdiff_lim
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hutilde_lim 1 zero_lt_one
  have hM_ex : ∃ M : ℝ, ∀ n : ℕ, F (s n) ≤ M := by
    let M₁ : ℝ := Finset.sup' (Finset.range (N₀ + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₀)⟩ (fun k ↦ energy (u_tilde k) V)
    refine ⟨max M₁ (F a + 1), fun n ↦ (hFn_le_utilde n).trans ?_⟩
    rcases le_or_gt N₀ n with hle | hlt
    · have hd := hN₀ n hle
      rw [Real.dist_eq, abs_lt] at hd
      exact le_trans (by linarith) (le_max_right _ _)
    · exact le_trans (Finset.le_sup' (fun k ↦ energy (u_tilde k) V)
        (Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt))) (le_max_left _ _)
  obtain ⟨M, hM⟩ := hM_ex
  obtain ⟨C₁, C₂, hC₁, _, hcoerc⟩ := h1_norm_sq_le_energy_add_sup_sq hV
  set R : ℝ := Real.sqrt (max (C₁ * M + C₂) 0)
  have hu_ball : ∀ n : ℕ, u n ∈ closedBall (0 : H1R) R := fun n ↦ by
    rw [mem_closedBall, dist_zero_right]
    have hsq := hcoerc (u n)
    rw [(mem_constraintSet_iff.mp (hu_mem n)).2, one_pow, mul_one] at hsq
    have hle : ‖u n‖ ^ 2 ≤ max (C₁ * M + C₂) 0 := by
      have hen : energy (u n) V ≤ M := by rw [← hFn_eq n]; exact hM n
      have h1 : C₁ * energy (u n) V + C₂ ≤ C₁ * M + C₂ := by
        linarith [mul_le_mul_of_nonneg_left hen hC₁.le]
      exact (hsq.trans h1).trans (le_max_left _ _)
    exact Real.le_sqrt_of_sq_le hle
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have hcomp : IsCompact (toWeakSpace ℝ H1R '' closedBall (0 : H1R) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace 0 R
  have hseq : IsSeqCompact (toWeakSpace ℝ H1R '' closedBall (0 : H1R) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcomp
  obtain ⟨w, hw_mem, ms, hms_mono, hms_lim⟩ :=
    hseq (fun n ↦ ⟨u (ns n), hu_ball (ns n), rfl⟩)
  obtain ⟨v_a, _, rfl⟩ := hw_mem
  let m : ℕ → ℕ := fun n ↦ ns (ms n)
  have hm_tendsto : Tendsto m atTop atTop := hns.comp hms_mono.tendsto_atTop
  have hsa_lim : Tendsto (fun n ↦ s (m n)) atTop (𝓝 a) := hs.comp hm_tendsto
  have hva_mem : v_a ∈ constraintSet a := by
    rw [mem_constraintSet_iff]
    have heval_lim : ∀ y : ℝ, Tendsto (fun n ↦ realLineEval (u (m n)) y) atTop
        (𝓝 (realLineEval v_a y)) := fun y ↦ by
      simpa only [realLineEvalCLM_apply] using
        TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hms_lim (realLineEvalCLM y)
    have hva_a : realLineEval v_a a = 1 := by
      have hconst_lim : Tendsto (fun n ↦ realLineEval (u (m n)) a) atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]
        have hdiff_sqrt : Tendsto (fun n ↦ Real.sqrt |s (m n) - a| * R) atTop (𝓝 0) := by
          have h0 : Tendsto (fun n ↦ Real.sqrt |s (m n) - a|) atTop (𝓝 0) := by
            simpa only [sub_self, _root_.abs_zero, Real.sqrt_zero] using
              (hsa_lim.sub_const a).abs.sqrt
          simpa using h0.mul_const R
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff_sqrt ε hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hd := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _))] at hd
        have h1 : realLineEval (u (m n)) (s (m n)) = 1 :=
          (mem_constraintSet_iff.mp (hu_mem (m n))).1
        have hderiv_le : ‖h1DerivL (u (m n))‖ ≤ R := by
          have hsq : ‖h1DerivL (u (m n))‖ ^ 2 ≤ ‖u (m n)‖ ^ 2 := by
            rw [norm_sq_h1_eq]; linarith [sq_nonneg ‖h1ValueL (u (m n))‖]
          have hnorm : ‖u (m n)‖ ≤ R := by
            have hb := hu_ball (m n); rwa [mem_closedBall, dist_zero_right] at hb
          exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
            (hsq.trans (pow_le_pow_left₀ (norm_nonneg _) hnorm 2))
        have hdist : |realLineEval (u (m n)) a - 1| ≤ Real.sqrt |s (m n) - a| * R := by
          rw [← h1]
          calc |realLineEval (u (m n)) a - realLineEval (u (m n)) (s (m n))|
              ≤ Real.sqrt |a - s (m n)| * ‖h1DerivL (u (m n))‖ :=
                abs_realLineEval_sub_le (u (m n)) (s (m n)) a
            _ = Real.sqrt |s (m n) - a| * ‖h1DerivL (u (m n))‖ := by rw [abs_sub_comm]
            _ ≤ Real.sqrt |s (m n) - a| * R :=
                mul_le_mul_of_nonneg_left hderiv_le (Real.sqrt_nonneg _)
        rw [Real.dist_eq]
        exact hdist.trans_lt hd
      exact tendsto_nhds_unique (heval_lim a) hconst_lim
    refine ⟨hva_a, le_antisymm ?_ ?_⟩
    · rw [realLineSupNorm_le_iff]
      intro y
      refine le_of_tendsto' (heval_lim y).abs fun n ↦ ?_
      calc |realLineEval (u (m n)) y|
          ≤ realLineSupNorm (u (m n)) := abs_realLineEval_le_realLineSupNorm (u (m n)) y
        _ = 1 := (mem_constraintSet_iff.mp (hu_mem (m n))).2
    · calc (1 : ℝ) = |realLineEval v_a a| := by rw [hva_a, abs_one]
        _ ≤ realLineSupNorm v_a := abs_realLineEval_le_realLineSupNorm v_a a
  have hliminf_le : (F a : EReal) ≤ liminf (fun n ↦ (F (s (m n)) : EReal)) atTop := by
    have h1 : (F a : EReal) ≤ (energy v_a V : EReal) := by
      rw [hFa_eq, ← hu_a_eq]
      exact firstStepMin_le_energy hva_mem V
    have h2 : (energy v_a V : EReal) ≤ liminf (fun n ↦ (energy (u (m n)) V : EReal)) atTop :=
      TauCeti.isWeakSeqLowerSemicontinuous_iff.mp (isWeakSeqLowerSemicontinuous_energy hV) hms_lim
    have hfun : (fun n ↦ (energy (u (m n)) V : EReal)) = fun n ↦ (F (s (m n)) : EReal) := by
      ext n; rw [hFn_eq (m n)]
    rw [hfun] at h2
    exact h1.trans h2
  have hutilde_m_lim : Tendsto (fun n ↦ energy (u_tilde (m n)) V) atTop (𝓝 (F a)) :=
    hutilde_lim.comp hm_tendsto
  refine ⟨ms, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  have hev_lo : ∀ᶠ n in atTop, F a - ε < F (s (m n)) := by
    have hlt : ((F a - ε : ℝ) : EReal) < liminf (fun n ↦ (F (s (m n)) : EReal)) atTop :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hliminf_le
    have hbdd : atTop.IsBoundedUnder (· ≥ ·) (fun n ↦ (F (s (m n)) : EReal)) :=
      ⟨⊥, eventually_map.mpr (Eventually.of_forall fun _ ↦ bot_le)⟩
    filter_upwards [Filter.eventually_lt_of_lt_liminf hlt hbdd] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  have hev_hi : ∀ᶠ n in atTop, F (s (m n)) < F a + ε := by
    filter_upwards [hutilde_m_lim.eventually (Metric.ball_mem_nhds (F a) hε)] with n hn
    rw [Real.dist_eq, abs_lt] at hn
    exact (hFn_le_utilde (m n)).trans_lt (by linarith)
  filter_upwards [hev_lo, hev_hi] with n hn_lo hn_hi
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Theorem `\ref{FC0}` (`EReal`-valued form): under the standing split-potential condition
\eqref{V01}, $a \mapsto F(a; V)$ is continuous on $\mathbb{R}$. -/
theorem continuous_firstStepMin {V : PotentialSpace} (hV : IsSplitPotential V) :
    Continuous (fun a : ℝ ↦ firstStepMin a V) := by
  have hfun : (fun a : ℝ ↦ firstStepMin a V) = fun a : ℝ ↦ ((firstStepMin a V).toReal : EReal) :=
    funext fun a ↦ by
      obtain ⟨u, _, hu_eq, _⟩ := exists_firstStepMin_attained hV a
      rw [hu_eq, EReal.toReal_coe]
  rw [hfun]
  exact continuous_coe_real_ereal.comp (continuous_firstStepMin_toReal hV)

end Papers.arxiv_2405_00730
