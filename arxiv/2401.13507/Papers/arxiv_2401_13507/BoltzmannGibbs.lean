module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Sebastiani, Marius Alexander
   Schmidt, "On the GREM approximation of TAP free energies", arXiv:2401.13507 (v1),
   https://arxiv.org/abs/2401.13507v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2401_13507.BoltzmannGibbsUpper
public import Papers.arxiv_2401_13507.Defs

import PaperLib.Probability.LargeDeviations.Basic
import PaperLib.Probability.LargeDeviations.Sanov
import PaperLib.Probability.LargeDeviations.SanovPolish
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Papers.arxiv_2401_13507.KullbackLeiblerTools
import TauCeti.Data.EReal.Operations
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# The Boltzmann–Gibbs Principle for GREM Approximations of TAP Free Energies

Formalization of the lower bound in Section 3 (`\ref{section_proof_gibbs}`) and Theorem 2.1
(`\ref{gibbs}`) of Sebastiani and Schmidt, *On the GREM approximation of TAP free energies*
(`arXiv:2401.13507v1`), building on `Papers.arxiv_2401_13507.BoltzmannGibbsUpper`, together with
a canonical continuous-disorder non-vacuity witness.

## Main declarations

* `gremCount_concentration`: second-moment concentration lower bound for `gremCount` around any
  strictly interior measure in `entropicSet` (`\eqref{concentration}`).
* `ae_eventually_le_gremFreeEnergy`: almost-sure lower bound via interior convex approximation.
* `boltzmannGibbsPrinciple`: Theorem 2.1 (`\eqref{GREM_TAP_free_energy_teor}`).
* `exists_gremDisorder_witness`: canonical continuous-state Gaussian disorder witness on `n = 2`.

## Source correspondence

* `main.tex` (`arXiv:2401.13507v1`):
  - Equation `\eqref{concentration}` and second-moment bound (`main.tex:419-439`):
    `gremCount_concentration`, `ae_eventually_le_gremFreeEnergy`.
  - Theorem `gibbs` (`\eqref{GREM_TAP_free_energy_teor}`, `main.tex:342-353`):
    `boltzmannGibbsPrinciple`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Real Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2401_13507

/-! ### 3. Second-Moment Concentration and Lower Bound of Theorem 2.1 -/

section LowerBound

private def joinVec {n : ℕ} (k : ℕ) (hk : k ≤ n) (u : Fin k → ℝ) (v : Fin (n - k) → ℝ) :
    Fin n → ℝ :=
  fun i ↦ if hi : i.1 < k then u ⟨i.1, hi⟩ else v ⟨i.1 - k, by omega⟩

private lemma continuous_joinVec {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    Continuous (fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) ↦ joinVec k hk p.1 p.2) :=
  continuous_pi fun i ↦ by
    dsimp only [joinVec]; split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp continuous_snd

private def joinEquiv {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    (Fin k → ℝ) × (Fin (n - k) → ℝ) ≃ᵐ (Fin n → ℝ) where
  toFun p := joinVec k hk p.1 p.2
  invFun x := (prefixProj k hk x, fun j ↦ x ⟨k + j.1, by omega⟩)
  left_inv p := Prod.ext (funext fun j ↦ by simp [prefixProj_apply, joinVec, j.isLt])
    (funext fun j ↦ by simp [joinVec, Nat.not_lt.2 (Nat.le_add_right k j.1)])
  right_inv x := funext fun i ↦ by
    dsimp only [joinVec]; split_ifs with hi
    · rw [prefixProj_apply]; exact congrArg x (Fin.ext rfl)
    · exact congrArg x (Fin.ext (Nat.add_sub_of_le (not_lt.1 hi)))
  measurable_toFun := (continuous_joinVec k hk).measurable
  measurable_invFun :=
    ((continuous_prefixProj k hk).prodMk (continuous_pi fun _ ↦ continuous_apply _)).measurable

private lemma measurePreserving_joinEquiv {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ)
    (k : ℕ) (hk : k ≤ n) :
    MeasurePreserving (joinEquiv k hk)
      ((prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)).prod
        (Measure.pi fun j : Fin (n - k) ↦ (μ ⟨k + j.1, by omega⟩ : Measure ℝ)))
      (prodMeasure μ : Measure (Fin n → ℝ)) where
  measurable := (joinEquiv k hk).measurable
  map_eq := by
    rw [prefixMarginal_prodMeasure, prodMeasure_toMeasure, prodMeasure_toMeasure]
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    have hpre : (joinEquiv k hk) ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi fun j : Fin k ↦ s (Fin.castLE hk j)) ×ˢ
          (Set.univ.pi fun j : Fin (n - k) ↦ s ⟨k + j.1, by omega⟩) := by
      ext ⟨u, v⟩
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      change (∀ i : Fin n, joinVec k hk u v i ∈ s i) ↔ _
      refine ⟨fun h ↦ ⟨fun j ↦ by simpa [joinVec, j.isLt] using h (Fin.castLE hk j),
        fun j : Fin (n - k) ↦ by
          simpa [joinVec, Nat.not_lt.2 (Nat.le_add_right k j.1)] using h ⟨k + j.1, by omega⟩⟩,
        fun ⟨hu, hv⟩ i ↦ ?_⟩
      dsimp only [joinVec]; split_ifs with hi
      · exact hu ⟨i.1, hi⟩
      · simpa [show (⟨k + (i.1 - k), by omega⟩ : Fin n) = i from
          Fin.ext (Nat.add_sub_of_le (not_lt.1 hi))] using hv ⟨i.1 - k, by omega⟩
    rw [(joinEquiv k hk).map_apply, hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hk))
    have hprod := (Fintype.prod_sum_type fun x ↦ (μ (e x) : Measure ℝ) (s (e x))).symm.trans
      (e.prod_comp fun i : Fin n ↦ (μ i : Measure ℝ) (s i))
    exact (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun j _ ↦ congrArg (fun i ↦ (μ i : Measure ℝ) (s i))
        (Fin.ext (by simp [e])))
      (Finset.prod_congr rfl fun j _ ↦ congrArg (fun i ↦ (μ i : Measure ℝ) (s i))
        (Fin.ext (by simp [e])))).trans hprod

private lemma integrable_exp_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {h : α → ℝ} (hh : Measurable h) (b : ℝ) (hb : ∀ a, h a ≤ b) :
    Integrable (fun a ↦ Real.exp (h a)) μ :=
  Integrable.of_bound (Real.continuous_exp.measurable.comp hh).aestronglyMeasurable (Real.exp b)
    (ae_of_all _ fun a ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (hb a))

private lemma exists_donskerVaradhan_bcf {n : ℕ} (μ₀ ν : ProbabilityMeasure (Fin n → ℝ))
    (hkl : klDiv (ν : Measure (Fin n → ℝ)) (μ₀ : Measure (Fin n → ℝ)) ≠ ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (Fin n → ℝ) →ᵇ ℝ,
      ∫ x : Fin n → ℝ, Real.exp (φ x) ∂(μ₀ : Measure (Fin n → ℝ)) = 1 ∧
      (klDiv (ν : Measure (Fin n → ℝ)) (μ₀ : Measure (Fin n → ℝ))).toReal - ε <
        ∫ x : Fin n → ℝ, φ x ∂(ν : Measure (Fin n → ℝ)) := by
  let D : ℝ := (klDiv (ν : Measure (Fin n → ℝ)) (μ₀ : Measure (Fin n → ℝ))).toReal
  rcases le_or_gt D (ε / 2) with hD_small | hD_large
  · exact ⟨0, by simp, by simp; linarith⟩
  · have hD_pos : 0 < D - ε / 2 := sub_pos.2 hD_large
    have hlt_kl : ENNReal.ofReal (D - ε / 2) <
        klDiv (ν : Measure (Fin n → ℝ)) (μ₀ : Measure (Fin n → ℝ)) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hD_pos.le hkl).2 (by dsimp only [D]; linarith)
    rw [TauCeti.klDiv_eq_iSup_boundedContinuousFunction_integral_sub_log_integral_exp,
      lt_iSup_iff] at hlt_kl
    obtain ⟨f, hf⟩ := hlt_kl
    have hf_sub : D - ε / 2 < ∫ x, f x ∂(ν : Measure (Fin n → ℝ)) -
        Real.log (∫ x, Real.exp (f x) ∂(μ₀ : Measure (Fin n → ℝ))) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hD_pos.le).1 hf
    let c : ℝ := Real.log (∫ x, Real.exp (f x) ∂(μ₀ : Measure (Fin n → ℝ)))
    let φ : (Fin n → ℝ) →ᵇ ℝ := f - BoundedContinuousFunction.const (Fin n → ℝ) c
    have hexp_pos : 0 < ∫ x, Real.exp (f x) ∂(μ₀ : Measure (Fin n → ℝ)) :=
      (Real.exp_pos (-‖f‖)).trans_le <| by
        simpa using (integral_mono (integrable_const (Real.exp (-‖f‖)))
          (integrable_exp_le (μ := (μ₀ : Measure (Fin n → ℝ)))
            f.continuous.measurable ‖f‖ f.apply_le_norm)
          fun x ↦ Real.exp_le_exp.2 (f.neg_norm_le_apply x))
    refine ⟨φ, ?_, ?_⟩
    · rw [show (fun x ↦ Real.exp (φ x)) = fun x ↦ Real.exp (f x) * Real.exp (-c) from
          funext fun x ↦ by simp [φ, sub_eq_add_neg, Real.exp_add],
        integral_mul_const, Real.exp_neg, Real.exp_log hexp_pos, mul_inv_cancel₀ hexp_pos.ne']
    · have hint_f : Integrable f (ν : Measure (Fin n → ℝ)) :=
        BoundedContinuousFunction.integrable (ν : Measure (Fin n → ℝ)) f
      rw [show ∫ x, φ x ∂(ν : Measure (Fin n → ℝ)) = ∫ x, f x ∂(ν : Measure (Fin n → ℝ)) - c from
        by simpa [φ] using integral_sub hint_f (integrable_const c)]
      dsimp only [c, D] at hf_sub ⊢; linarith

private lemma condLogMGF_bcf {n : ℕ} (μ : Fin n → ProbabilityMeasure ℝ) (φ : (Fin n → ℝ) →ᵇ ℝ)
    (hφ_norm : ∫ x : Fin n → ℝ, Real.exp (φ x) ∂(prodMeasure μ : Measure (Fin n → ℝ)) = 1)
    (k : ℕ) (hk : k ≤ n) :
    ∃ f_tilde : (Fin k → ℝ) →ᵇ ℝ,
      (∀ u : Fin k → ℝ, Real.exp (f_tilde u) =
        ∫ v : Fin (n - k) → ℝ, Real.exp (φ (joinVec k hk u v))
          ∂(Measure.pi fun j : Fin (n - k) ↦ (μ ⟨k + j.1, by omega⟩ : Measure ℝ))) ∧
      (∀ ν : ProbabilityMeasure (Fin n → ℝ),
        klDiv (prefixMarginal k hk ν : Measure (Fin k → ℝ))
          (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ)) ≠ ⊤ →
        ∫ u : Fin k → ℝ, f_tilde u ∂(prefixMarginal k hk ν : Measure (Fin k → ℝ)) ≤
          (klDiv (prefixMarginal k hk ν : Measure (Fin k → ℝ))
            (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ))).toReal) := by
  let μ_suff : Measure (Fin (n - k) → ℝ) :=
    Measure.pi fun j : Fin (n - k) ↦ (μ ⟨k + j.1, by omega⟩ : Measure ℝ)
  let F : (Fin k → ℝ) → (Fin (n - k) → ℝ) → ℝ := fun u v ↦ Real.exp (φ (joinVec k hk u v))
  have hF_meas : ∀ u, AEStronglyMeasurable (F u) μ_suff := fun u ↦
    (Real.continuous_exp.comp (φ.continuous.comp
      ((continuous_joinVec k hk).comp (continuous_const.prodMk continuous_id)))).measurable
      |>.aestronglyMeasurable
  have hF_bound : ∀ u, ∀ᵐ v ∂μ_suff, ‖F u v‖ ≤ Real.exp ‖φ‖ := fun u ↦ ae_of_all _ fun v ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.2 (φ.apply_le_norm _)
  have hI_cont : Continuous (fun u ↦ ∫ v, F u v ∂μ_suff) :=
    continuous_of_dominated hF_meas hF_bound (integrable_const _) <| ae_of_all _ fun _ ↦
      Real.continuous_exp.comp (φ.continuous.comp
        ((continuous_joinVec k hk).comp (continuous_id.prodMk continuous_const)))
  have hI_bounds : ∀ u, Real.exp (-‖φ‖) ≤ ∫ v, F u v ∂μ_suff ∧
      ∫ v, F u v ∂μ_suff ≤ Real.exp ‖φ‖ := fun u ↦ by
    have hF_int : Integrable (F u) μ_suff := Integrable.of_bound (hF_meas u) _ (hF_bound u)
    exact ⟨by simpa using (integral_mono (integrable_const (Real.exp (-‖φ‖))) hF_int
        fun v ↦ Real.exp_le_exp.2 (φ.neg_norm_le_apply _)),
      by simpa using (integral_mono hF_int (integrable_const (Real.exp ‖φ‖))
        fun v ↦ Real.exp_le_exp.2 (φ.apply_le_norm _))⟩
  have hI_pos : ∀ u, 0 < ∫ v, F u v ∂μ_suff :=
    fun u ↦ (Real.exp_pos (-‖φ‖)).trans_le (hI_bounds u).1
  let f_tilde := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun u ↦ Real.log (∫ v, F u v ∂μ_suff))
    (Continuous.log hI_cont fun u ↦ (hI_pos u).ne') ‖φ‖ fun u ↦ abs_le.2
      ⟨by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) (hI_bounds u).1,
       by simpa [Real.log_exp] using Real.log_le_log (hI_pos u) (hI_bounds u).2⟩
  have hexp_eq : ∀ u, Real.exp (f_tilde u) = ∫ v, F u v ∂μ_suff := fun u ↦ Real.exp_log (hI_pos u)
  refine ⟨f_tilde, hexp_eq, fun ν hkl ↦ ?_⟩
  let μ_pref := (prefixMarginal k hk (prodMeasure μ) : Measure (Fin k → ℝ))
  have hint_prod : Integrable (fun p : (Fin k → ℝ) × (Fin (n - k) → ℝ) ↦ F p.1 p.2)
      (μ_pref.prod μ_suff) :=
    integrable_exp_le (φ.continuous.comp (continuous_joinVec k hk)).measurable ‖φ‖
      fun _ ↦ φ.apply_le_norm _
  have hexp_pref_eq : ∫ u, Real.exp (f_tilde u) ∂μ_pref = 1 := by
    simp_rw [hexp_eq]; rw [← integral_prod _ hint_prod]
    exact ((measurePreserving_joinEquiv μ k hk).integral_comp' (fun x ↦ Real.exp (φ x))).trans
      hφ_norm
  have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv
    (μ := (prefixMarginal k hk ν : Measure (Fin k → ℝ))) (ν := μ_pref)
    (BoundedContinuousFunction.integrable (prefixMarginal k hk ν : Measure (Fin k → ℝ)) f_tilde)
    (integrable_exp_le f_tilde.continuous.measurable ‖f_tilde‖ f_tilde.apply_le_norm)
  rw [hexp_pref_eq, Real.log_one, sub_zero] at hdv
  exact ENNReal.ofReal_le_iff_le_toReal hkl |>.1 hdv

private lemma indepFun_gremEmpirical_of_zero_ne {n : ℕ} (hn : 0 < n) {γ : Fin n → ℝ} {Θ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : GremNode n → Ω → ℝ}
    (hX_ind : iIndepFun X P) (hX_meas : ∀ node : GremNode n, AEMeasurable (X node) P)
    {N : ℕ} [NeZero N] {α α' : GremIndex γ Θ N} (hne : α ⟨0, hn⟩ ≠ α' ⟨0, hn⟩) :
    gremEmpirical γ Θ X N α ⟂ᵢ[P] gremEmpirical γ Θ X N α' := by
  classical
  let nodeFn (β : GremIndex γ Θ N) (p : Fin N × Fin n) : GremNode n :=
    ⟨p.2, gremPrefix p.2 β, p.1.1⟩
  let S := Finset.univ.image (nodeFn α); let T := Finset.univ.image (nodeFn α')
  have hST : Disjoint S T := Finset.disjoint_left.2 fun x hxS hxT ↦ by
    rcases Finset.mem_image.1 hxS with ⟨⟨i₁, k₁⟩, _, rfl⟩
    rcases Finset.mem_image.1 hxT with ⟨⟨i₂, k₂⟩, _, hEq⟩
    obtain rfl : k₂ = k₁ := congrArg Sigma.fst hEq
    have h0 := congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp hEq).2))
      ⟨0, Nat.zero_lt_succ k₂.1⟩
    simp only [gremPrefix_apply] at h0; exact hne (Fin.ext h0).symm
  let eval (β : GremIndex γ Θ N) (R : Finset (GremNode n))
      (hR : ∀ p : Fin N × Fin n, nodeFn β p ∈ R) (z : R → ℝ) :=
    TauCeti.Probability.empiricalMeasureOfFintype fun (i : Fin N) (k : Fin n) ↦
      z ⟨nodeFn β (i, k), hR (i, k)⟩
  have heval_meas : ∀ β R hR, Measurable (eval β R hR) := fun β R hR ↦
    TauCeti.Probability.measurable_empiricalMeasureOfFintype.comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  have heval_eq : ∀ β R hR, (eval β R hR ∘ fun ω (p : R) ↦ X p.1 ω) =
      gremEmpirical γ Θ X N β := fun β R hR ↦ funext fun ω ↦ by
    rw [Function.comp_apply, gremEmpirical_def]
    exact congrArg TauCeti.Probability.empiricalMeasureOfFintype
      (funext fun i ↦ funext fun k ↦ by simp [nodeFn, gremVec_apply])
  have hS : ∀ p, nodeFn α p ∈ S := fun p ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p)
  have hT : ∀ p, nodeFn α' p ∈ T := fun p ↦ Finset.mem_image_of_mem _ (Finset.mem_univ p)
  rw [← heval_eq α S hS, ← heval_eq α' T hT]
  exact (hX_ind.indepFun_finset₀ S T hST hX_meas).comp (heval_meas α S hS) (heval_meas α' T hT)

private abbrev PairIdx (n m : ℕ) : Type := Fin m ⊕ (Fin (n - m) ⊕ Fin (n - m))

private def pairCoord {n m : ℕ} (hm : m ≤ n) : PairIdx n m → Fin n
  | .inl j => Fin.castLE hm j
  | .inr (.inl j) => ⟨m + j.1, by omega⟩
  | .inr (.inr j) => ⟨m + j.1, by omega⟩

private def pairNode {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {N m : ℕ} (hm : m ≤ n)
    (α α' : GremIndex γ Θ N) (p : (_ : Fin N) × PairIdx n m) : GremNode n :=
  match p.2 with
  | .inl j => ⟨Fin.castLE hm j, gremPrefix (Fin.castLE hm j) α, p.1.1⟩
  | .inr (.inl j) => ⟨⟨m + j.1, by omega⟩, gremPrefix ⟨m + j.1, by omega⟩ α, p.1.1⟩
  | .inr (.inr j) => ⟨⟨m + j.1, by omega⟩, gremPrefix ⟨m + j.1, by omega⟩ α', p.1.1⟩

private lemma pairNode_fst {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {N m : ℕ} (hm : m ≤ n)
    (α α' : GremIndex γ Θ N) (p : (_ : Fin N) × PairIdx n m) :
    (pairNode hm α α' p).1 = pairCoord hm p.2 := by
  rcases p with ⟨i, j | (j | j)⟩ <;> rfl

private lemma pairNode_snd_snd {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {N m : ℕ} (hm : m ≤ n)
    (α α' : GremIndex γ Θ N) (p : (_ : Fin N) × PairIdx n m) :
    (pairNode hm α α' p).2.2 = p.1.1 := by
  rcases p with ⟨i, j | (j | j)⟩ <;> rfl

private lemma pairNode_inj {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {N m : ℕ} (hm_lt : m < n)
    {α α' : GremIndex γ Θ N} (h_ne : α ⟨m, hm_lt⟩ ≠ α' ⟨m, hm_lt⟩) :
    Function.Injective (pairNode hm_lt.le α α') := by
  rintro ⟨i₁, s₁⟩ ⟨i₂, s₂⟩ h
  have hk := congrArg (fun x ↦ (Sigma.fst x).1) h
  obtain rfl : i₁ = i₂ := Fin.ext (by
    simpa [pairNode_snd_snd] using congrArg (fun x : GremNode n ↦ x.2.2) h)
  rcases s₁ with j₁ | (j₁ | j₁) <;> rcases s₂ with j₂ | (j₂ | j₂) <;>
    simp only [pairNode, Fin.val_castLE] at hk
  · obtain rfl : j₁ = j₂ := Fin.ext hk; rfl
  · omega
  · omega
  · omega
  · obtain rfl : j₁ = j₂ := Fin.ext (by omega); rfl
  · obtain rfl : j₁ = j₂ := Fin.ext (by omega)
    have hanc := congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      ⟨m, by simp only [Nat.lt_succ_iff]; omega⟩
    simp only [gremPrefix_apply] at hanc; exact absurd (Fin.ext hanc) h_ne
  · omega
  · obtain rfl : j₁ = j₂ := Fin.ext (by omega)
    have hanc := congrFun (congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
      ⟨m, by simp only [Nat.lt_succ_iff]; omega⟩
    simp only [gremPrefix_apply] at hanc; exact absurd (Fin.ext hanc).symm h_ne
  · obtain rfl : j₁ = j₂ := Fin.ext (by omega); rfl

private lemma gremVec_eq_joinVec_left {n : ℕ} {Ω : Type*} {γ : Fin n → ℝ} {Θ : ℝ}
    {X : GremNode n → Ω → ℝ} {N m : ℕ} (hm : m ≤ n) (α α' : GremIndex γ Θ N) (ω : Ω)
    (i : Fin N) :
    gremVec γ Θ X N α i.1 ω = joinVec m hm (fun j ↦ X (pairNode hm α α' ⟨i, .inl j⟩) ω)
      (fun j ↦ X (pairNode hm α α' ⟨i, .inr (.inl j)⟩) ω) := by
  ext l; rw [gremVec_apply]; dsimp only [joinVec, pairNode]
  split_ifs with hl
  · rfl
  · have hg : ∀ a b : Fin n, a = b →
        X ⟨a, gremPrefix a α, i.1⟩ ω = X ⟨b, gremPrefix b α, i.1⟩ ω := by rintro a _ rfl; rfl
    exact (hg _ _ (Fin.ext (Nat.add_sub_of_le (not_lt.1 hl)))).symm

private lemma gremVec_eq_joinVec_right {n : ℕ} {Ω : Type*} {γ : Fin n → ℝ} {Θ : ℝ}
    {X : GremNode n → Ω → ℝ} {N m : ℕ} (hm : m ≤ n) {α α' : GremIndex γ Θ N}
    (h_eq : ∀ j : Fin m, α (Fin.castLE hm j) = α' (Fin.castLE hm j)) (ω : Ω) (i : Fin N) :
    gremVec γ Θ X N α' i.1 ω = joinVec m hm (fun j ↦ X (pairNode hm α α' ⟨i, .inl j⟩) ω)
      (fun j ↦ X (pairNode hm α α' ⟨i, .inr (.inr j)⟩) ω) := by
  ext l; rw [gremVec_apply]; dsimp only [joinVec, pairNode]
  split_ifs with hl
  · refine congrArg (fun p ↦ X p ω) (Sigma.ext rfl (heq_of_eq (Prod.ext (funext fun r ↦ ?_) rfl)))
    simp only [gremPrefix_apply]
    exact congrArg Fin.val (h_eq ⟨r.1, lt_of_lt_of_le r.isLt (Nat.succ_le_of_lt hl)⟩).symm
  · have hg : ∀ a b : Fin n, a = b →
        X ⟨a, gremPrefix a α', i.1⟩ ω = X ⟨b, gremPrefix b α', i.1⟩ ω := by rintro a _ rfl; rfl
    exact (hg _ _ (Fin.ext (Nat.add_sub_of_le (not_lt.1 hl)))).symm

private lemma prefixProj_joinVec {n m : ℕ} (hm : m ≤ n) (u : Fin m → ℝ) (v : Fin (n - m) → ℝ) :
    prefixProj m hm (joinVec m hm u v) = u :=
  funext fun j ↦ by simp [prefixProj_apply, joinVec, j.isLt]

private def pairFactor {n m : ℕ} (hm : m ≤ n) (φ : (Fin n → ℝ) →ᵇ ℝ)
    (f_tilde : (Fin m → ℝ) →ᵇ ℝ) (s : PairIdx n m → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (
    φ (joinVec m hm (fun j ↦ s (.inl j)) (fun j ↦ s (.inr (.inl j)))) +
      φ (joinVec m hm (fun j ↦ s (.inl j)) (fun j ↦ s (.inr (.inr j)))) -
      f_tilde (fun j ↦ s (.inl j))))

private lemma measurable_pairFactor {n m : ℕ} (hm : m ≤ n) (φ : (Fin n → ℝ) →ᵇ ℝ)
    (f_tilde : (Fin m → ℝ) →ᵇ ℝ) : Measurable (pairFactor hm φ f_tilde) := by
  have h0 : Continuous (fun s : PairIdx n m → ℝ ↦ fun j : Fin m ↦ s (.inl j)) :=
    continuous_pi fun _ ↦ continuous_apply _
  have h1c : Continuous (fun s : PairIdx n m → ℝ ↦ fun j : Fin (n - m) ↦ s (.inr (.inl j))) :=
    continuous_pi fun _ ↦ continuous_apply _
  have h2c : Continuous (fun s : PairIdx n m → ℝ ↦ fun j : Fin (n - m) ↦ s (.inr (.inr j))) :=
    continuous_pi fun _ ↦ continuous_apply _
  exact (ENNReal.continuous_ofReal.comp <| Real.continuous_exp.comp
    (((φ.continuous.comp ((continuous_joinVec m hm).comp (h0.prodMk h1c))).add
      (φ.continuous.comp ((continuous_joinVec m hm).comp (h0.prodMk h2c)))).sub
      (f_tilde.continuous.comp h0))).measurable

private lemma pair_exp_lintegral_eq_one {n m : ℕ} (hm : m ≤ n)
    (μ : Fin n → ProbabilityMeasure ℝ) (φ : (Fin n → ℝ) →ᵇ ℝ) (f_tilde : (Fin m → ℝ) →ᵇ ℝ)
    (hf_eq : ∀ u : Fin m → ℝ, Real.exp (f_tilde u) =
      ∫ v : Fin (n - m) → ℝ, Real.exp (φ (joinVec m hm u v))
        ∂(Measure.pi fun j : Fin (n - m) ↦ (μ ⟨m + j.1, by omega⟩ : Measure ℝ)))
    (hφ_norm : ∫ x : Fin n → ℝ, Real.exp (φ x) ∂(prodMeasure μ : Measure (Fin n → ℝ)) = 1) :
    ∫⁻ s : PairIdx n m → ℝ, pairFactor hm φ f_tilde s
      ∂(Measure.pi fun s : PairIdx n m ↦ (μ (pairCoord hm s) : Measure ℝ)) = 1 := by
  let μ_s : PairIdx n m → Measure ℝ := fun s ↦ (μ (pairCoord hm s) : Measure ℝ)
  let μ_pref := (prefixMarginal m hm (prodMeasure μ) : Measure (Fin m → ℝ))
  let μ_suff := Measure.pi fun j : Fin (n - m) ↦ (μ ⟨m + j.1, by omega⟩ : Measure ℝ)
  let e1 := MeasurableEquiv.sumPiEquivProdPi (fun _ : PairIdx n m ↦ ℝ)
  let e2 := (MeasurableEquiv.refl (Fin m → ℝ)).prodCongr
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (n - m) ⊕ Fin (n - m) ↦ ℝ))
  have h1 : MeasurePreserving e1 (Measure.pi μ_s)
      (μ_pref.prod (Measure.pi fun s : Fin (n - m) ⊕ Fin (n - m) ↦ μ_s (.inr s))) :=
    ⟨e1.measurable, (measurePreserving_sumPiEquivProdPi μ_s).map_eq.trans <| by
      rw [show μ_pref = Measure.pi fun j : Fin m ↦ μ_s (.inl j) by
        dsimp only [μ_pref]; rw [prefixMarginal_prodMeasure, prodMeasure_toMeasure]; rfl]⟩
  have h2 : MeasurePreserving e2
      (μ_pref.prod (Measure.pi fun s : Fin (n - m) ⊕ Fin (n - m) ↦ μ_s (.inr s)))
      (μ_pref.prod (μ_suff.prod μ_suff)) :=
    ⟨e2.measurable, ((MeasurePreserving.id μ_pref).prod (measurePreserving_sumPiEquivProdPi
      (fun s : Fin (n - m) ⊕ Fin (n - m) ↦ μ_s (.inr s)))).map_eq⟩
  let G : (Fin m → ℝ) × ((Fin (n - m) → ℝ) × (Fin (n - m) → ℝ)) → ℝ := fun t ↦
    Real.exp (φ (joinVec m hm t.1 t.2.1) + φ (joinVec m hm t.1 t.2.2) - f_tilde t.1)
  have hG_arg : Measurable (fun t : (Fin m → ℝ) × ((Fin (n - m) → ℝ) × (Fin (n - m) → ℝ)) ↦
      φ (joinVec m hm t.1 t.2.1) + φ (joinVec m hm t.1 t.2.2) - f_tilde t.1) :=
    (((φ.continuous.comp ((continuous_joinVec m hm).comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).add
      (φ.continuous.comp ((continuous_joinVec m hm).comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).sub
      (f_tilde.continuous.comp continuous_fst)).measurable
  have hG_int : Integrable G (μ_pref.prod (μ_suff.prod μ_suff)) :=
    integrable_exp_le hG_arg (2 * ‖φ‖ + ‖f_tilde‖) fun t ↦ by
      linarith [φ.apply_le_norm (joinVec m hm t.1 t.2.1),
        φ.apply_le_norm (joinVec m hm t.1 t.2.2), f_tilde.neg_norm_le_apply t.1]
  change ∫⁻ s, ENNReal.ofReal (G ((e2 ∘ e1) s)) ∂(Measure.pi μ_s) = 1
  rw [(h2.comp h1).lintegral_comp (f := fun t ↦ ENNReal.ofReal (G t))
      (ENNReal.continuous_ofReal.measurable.comp (Real.continuous_exp.measurable.comp hG_arg)),
    ← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  suffices h : ∫ t, G t ∂(μ_pref.prod (μ_suff.prod μ_suff)) = 1 by rw [h, ENNReal.ofReal_one]
  rw [integral_prod _ hG_int]
  have hinner : ∀ u : Fin m → ℝ, ∫ q : (Fin (n - m) → ℝ) × (Fin (n - m) → ℝ),
      G (u, q) ∂(μ_suff.prod μ_suff) =
      ∫ v' : Fin (n - m) → ℝ, Real.exp (φ (joinVec m hm u v')) ∂μ_suff := fun u ↦ by
    have hsep : (fun q : (Fin (n - m) → ℝ) × (Fin (n - m) → ℝ) ↦ G (u, q)) = fun q ↦
        (Real.exp (-f_tilde u) * Real.exp (φ (joinVec m hm u q.1))) *
          Real.exp (φ (joinVec m hm u q.2)) := funext fun q ↦ by
      dsimp only [G]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hq_int : Integrable (fun q : (Fin (n - m) → ℝ) × (Fin (n - m) → ℝ) ↦ G (u, q))
        (μ_suff.prod μ_suff) :=
      integrable_exp_le (hG_arg.comp (continuous_const.prodMk continuous_id).measurable)
        (2 * ‖φ‖ + ‖f_tilde‖) fun q ↦ by
        linarith [φ.apply_le_norm (joinVec m hm u q.1),
          φ.apply_le_norm (joinVec m hm u q.2), f_tilde.neg_norm_le_apply u]
    rw [hsep, integral_prod _ (by simpa only [← hsep] using hq_int)]
    simp_rw [integral_const_mul]; rw [integral_mul_const, integral_const_mul]
    have hv_int := integrable_exp_le (μ := μ_suff)
      (φ.continuous.comp ((continuous_joinVec m hm).comp
        ((continuous_const (y := u)).prodMk continuous_id))).measurable
      ‖φ‖ fun _ ↦ φ.apply_le_norm _
    have hpos : 0 < ∫ v' : Fin (n - m) → ℝ, Real.exp (φ (joinVec m hm u v')) ∂μ_suff :=
      (Real.exp_pos (-‖φ‖)).trans_le (by
        simpa using integral_mono (integrable_const (Real.exp (-‖φ‖))) hv_int
          (fun v ↦ Real.exp_le_exp.2 (φ.neg_norm_le_apply _)))
    rw [mul_right_comm, Real.exp_neg, hf_eq u, inv_mul_cancel₀ hpos.ne', one_mul]
  simp_rw [hinner]
  have hprod_int : Integrable (fun p : (Fin m → ℝ) × (Fin (n - m) → ℝ) ↦
      Real.exp (φ (joinVec m hm p.1 p.2))) (μ_pref.prod μ_suff) :=
    integrable_exp_le (φ.continuous.comp (continuous_joinVec m hm)).measurable
      ‖φ‖ fun _ ↦ φ.apply_le_norm _
  rw [← integral_prod _ hprod_int]
  exact ((measurePreserving_joinEquiv μ m hm).integral_comp' (fun x ↦ Real.exp (φ x))).trans
    hφ_norm

private lemma pair_event_subset_exp_ge {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ} {Ω : Type*}
    {X : GremNode n → Ω → ℝ} {N : ℕ} [NeZero N] {m : ℕ} (hm : m ≤ n) {α α' : GremIndex γ Θ N}
    (φ : (Fin n → ℝ) →ᵇ ℝ) (f_tilde : (Fin m → ℝ) →ᵇ ℝ)
    {U : Set (ProbabilityMeasure (Fin n → ℝ))} {a b : ℝ}
    (hU_phi : ∀ τ ∈ U, a ≤ ∫ x : Fin n → ℝ, φ x ∂(τ : Measure (Fin n → ℝ)))
    (hU_ftilde : ∀ τ ∈ U,
      ∫ u : Fin m → ℝ, f_tilde u ∂(prefixMarginal m hm τ : Measure (Fin m → ℝ)) ≤ b) :
    {ω | gremEmpirical γ Θ X N α ω ∈ U ∧ gremEmpirical γ Θ X N α' ω ∈ U} ⊆
      {ω | ENNReal.ofReal (Real.exp ((N : ℝ) * (2 * a - b))) ≤
        ∏ i : Fin N, ENNReal.ofReal (Real.exp (
          φ (gremVec γ Θ X N α i.1 ω) + φ (gremVec γ Θ X N α' i.1 ω) -
          f_tilde (prefixProj m hm (gremVec γ Θ X N α i.1 ω))))} := by
  intro ω ⟨hα, hα'⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hint1 := hU_phi _ hα; have hint2 := hU_phi _ hα'; have hint3 := hU_ftilde _ hα
  rw [gremEmpirical_def, TauCeti.Probability.integral_empiricalMeasureOfFintype
    φ.continuous.stronglyMeasurable] at hint1 hint2
  rw [prefixMarginal_def, gremEmpirical_def,
    TauCeti.Probability.map_empiricalMeasureOfFintype (measurable_prefixProj m hm),
    TauCeti.Probability.integral_empiricalMeasureOfFintype
      f_tilde.continuous.stronglyMeasurable] at hint3
  simp only [Fintype.card_fin] at hint1 hint2 hint3
  have hmul_inv : ∀ s : ℝ, (N : ℝ) * ((N : ℝ)⁻¹ * s) = s := fun s ↦ by field_simp
  have hsum_le : (N : ℝ) * (2 * a - b) ≤
      ∑ i : Fin N, (φ (gremVec γ Θ X N α i.1 ω) + φ (gremVec γ Θ X N α' i.1 ω) -
        f_tilde (prefixProj m hm (gremVec γ Θ X N α i.1 ω))) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    exact (sub_le_sub (add_le_add
        ((mul_le_mul_of_nonneg_left hint1 hN_pos.le).trans_eq (hmul_inv _))
        ((mul_le_mul_of_nonneg_left hint2 hN_pos.le).trans_eq (hmul_inv _)))
      ((hmul_inv _).symm.trans_le
        (mul_le_mul_of_nonneg_left hint3 hN_pos.le))).trans_eq' (by ring)
  rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le,
    ← Real.exp_sum]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hsum_le)

private lemma hasLaw_pairArray {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    (μ : Fin n → ProbabilityMeasure ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    (N : ℕ) {m : ℕ} (hm_lt : m < n) {α α' : GremIndex γ Θ N}
    (h_ne : α ⟨m, hm_lt⟩ ≠ α' ⟨m, hm_lt⟩) :
    HasLaw (fun ω (i : Fin N) (s : PairIdx n m) ↦ X (pairNode hm_lt.le α α' ⟨i, s⟩) ω)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun s : PairIdx n m ↦
        (μ (pairCoord hm_lt.le s) : Measure ℝ)) P := by
  have hpi := (hX_ind.precomp (pairNode_inj hm_lt h_ne)).hasLaw_pi fun p ↦ by
    have h := hX_law (pairNode hm_lt.le α α' p)
    rwa [pairNode_fst hm_lt.le α α' p] at h
  exact (TauCeti.measurePreserving_piCurry (fun (_ : Fin N) (s : PairIdx n m) ↦
    (μ (pairCoord hm_lt.le s) : Measure ℝ))).comp_hasLaw hpi

private lemma pair_prob_le_of_first_diff {n : ℕ} {γ : Fin n → ℝ} {Θ : ℝ}
    (μ : Fin n → ProbabilityMeasure ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    {N : ℕ} [NeZero N] {m : ℕ} (hm_lt : m < n) {α α' : GremIndex γ Θ N}
    (h_eq : ∀ j : Fin m, α (Fin.castLE hm_lt.le j) = α' (Fin.castLE hm_lt.le j))
    (h_ne : α ⟨m, hm_lt⟩ ≠ α' ⟨m, hm_lt⟩)
    (φ : (Fin n → ℝ) →ᵇ ℝ) (f_tilde : (Fin m → ℝ) →ᵇ ℝ)
    (hf_eq : ∀ u : Fin m → ℝ, Real.exp (f_tilde u) =
      ∫ v : Fin (n - m) → ℝ, Real.exp (φ (joinVec m hm_lt.le u v))
        ∂(Measure.pi fun j : Fin (n - m) ↦ (μ ⟨m + j.1, by omega⟩ : Measure ℝ)))
    (hφ_norm : ∫ x : Fin n → ℝ, Real.exp (φ x) ∂(prodMeasure μ : Measure (Fin n → ℝ)) = 1)
    {U : Set (ProbabilityMeasure (Fin n → ℝ))} {a b : ℝ}
    (hU_phi : ∀ τ ∈ U, a ≤ ∫ x : Fin n → ℝ, φ x ∂(τ : Measure (Fin n → ℝ)))
    (hU_ftilde : ∀ τ ∈ U,
      ∫ u : Fin m → ℝ, f_tilde u ∂(prefixMarginal m hm_lt.le τ : Measure (Fin m → ℝ)) ≤ b) :
    P {ω | gremEmpirical γ Θ X N α ω ∈ U ∧ gremEmpirical γ Θ X N α' ω ∈ U} ≤
      ENNReal.ofReal (Real.exp (-((N : ℝ) * (2 * a - b)))) := by
  classical
  have hm := hm_lt.le; have hlaw_s := hasLaw_pairArray μ hX_ind hX_law N hm_lt h_ne
  have hg_meas := measurable_pairFactor hm φ f_tilde
  have hΦ_meas : Measurable
      (fun x : Fin N → PairIdx n m → ℝ ↦ ∏ i : Fin N, pairFactor hm φ f_tilde (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦ hg_meas.comp (measurable_pi_apply i)
  have hZ_lint : ∫⁻ ω,
      (∏ i : Fin N, pairFactor hm φ f_tilde (fun s ↦ X (pairNode hm α α' ⟨i, s⟩) ω)) ∂P = 1 := by
    rw [hlaw_s.lintegral_comp (f := fun x : Fin N → PairIdx n m → ℝ ↦
        ∏ i : Fin N, pairFactor hm φ f_tilde (x i)) hΦ_meas.aemeasurable,
      TauCeti.lintegral_fintype_prod_eq_prod _ (fun _ ↦ hg_meas)]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [pair_exp_lintegral_eq_one hm μ φ f_tilde hf_eq hφ_norm, one_pow]
  have hZ_eq : ∀ ω, (∏ i : Fin N, pairFactor hm φ f_tilde (fun s ↦ X (pairNode hm α α' ⟨i, s⟩) ω)) =
      ∏ i : Fin N, ENNReal.ofReal (Real.exp (
        φ (gremVec γ Θ X N α i.1 ω) + φ (gremVec γ Θ X N α' i.1 ω) -
        f_tilde (prefixProj m hm (gremVec γ Θ X N α i.1 ω)))) := fun ω ↦
    Finset.prod_congr rfl fun i _ ↦ by
      dsimp only [pairFactor]
      rw [gremVec_eq_joinVec_left hm α α' ω i, gremVec_eq_joinVec_right hm h_eq ω i,
        prefixProj_joinVec]
  have hsub : {ω | gremEmpirical γ Θ X N α ω ∈ U ∧ gremEmpirical γ Θ X N α' ω ∈ U} ⊆
      {ω | ENNReal.ofReal (Real.exp ((N : ℝ) * (2 * a - b))) ≤
        ∏ i : Fin N, pairFactor hm φ f_tilde (fun s ↦ X (pairNode hm α α' ⟨i, s⟩) ω)} :=
    (pair_event_subset_exp_ge hm φ f_tilde hU_phi hU_ftilde).trans fun ω h ↦ by
      dsimp only [Set.mem_ofPred_eq] at h ⊢; exact h.trans_eq (hZ_eq ω).symm
  have hmarkov := (mul_le_mul_of_nonneg_left (measure_mono hsub) bot_le).trans
    ((mul_meas_ge_le_lintegral₀ (hΦ_meas.comp_aemeasurable hlaw_s.aemeasurable)
      (ENNReal.ofReal (Real.exp ((N : ℝ) * (2 * a - b))))).trans hZ_lint.le)
  refine (mul_le_mul_of_nonneg_left hmarkov bot_le).trans_eq' ?_ |>.trans (mul_one _).le
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul]

private lemma card_pair_prefix_eq_le {n : ℕ} {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1)
    (Θ : ℝ) (N : ℕ) (m : ℕ) (hm : m ≤ n) :
    ((Finset.univ.filter (fun p : GremIndex γ Θ N × GremIndex γ Θ N ↦
        ∀ j : Fin m, p.1 (Fin.castLE hm j) = p.2 (Fin.castLE hm j))).card : ℝ) ≤
      Real.exp ((N : ℝ) * (2 * Θ * Real.log 2 - entropicBound γ Θ m hm)) := by
  let P_m := Finset.univ.filter (fun p : GremIndex γ Θ N × GremIndex γ Θ N ↦
    ∀ j : Fin m, p.1 (Fin.castLE hm j) = p.2 (Fin.castLE hm j))
  let R_m := GremIndex γ Θ N × (Π j : Fin (n - m), Fin (branchCount γ Θ N ⟨m + j.1, by omega⟩))
  let f : P_m → R_m := fun p ↦ (p.1.1, fun j ↦ p.1.2 ⟨m + j.1, by omega⟩)
  have hf_inj : Function.Injective f := by
    rintro ⟨⟨α₁, α₁'⟩, hp₁⟩ ⟨⟨α₂, α₂'⟩, hp₂⟩ hEq
    have hα : α₁ = α₂ := congrArg Prod.fst hEq
    have hsuff := congrFun (congrArg Prod.snd hEq)
    have h1 := (Finset.mem_filter.1 hp₁).2; have h2 := (Finset.mem_filter.1 hp₂).2
    refine Subtype.ext (Prod.ext hα (funext fun i ↦ ?_))
    by_cases hi : i.1 < m
    · rw [show i = Fin.castLE hm ⟨i.1, hi⟩ from Fin.ext rfl, ← h1 ⟨i.1, hi⟩, hα, h2 ⟨i.1, hi⟩]
    · rw [show i = ⟨m + (i.1 - m), by omega⟩ from Fin.ext (Nat.add_sub_of_le (not_lt.1 hi)).symm]
      exact hsuff ⟨i.1 - m, by omega⟩
  refine (show (P_m.card : ℝ) ≤ (Fintype.card R_m : ℝ) by
    exact_mod_cast (Fintype.card_coe P_m).symm.trans_le
      (Fintype.card_le_of_injective f hf_inj)).trans ?_
  rw [Fintype.card_prod]; simp only [Fintype.card_pi, Fintype.card_fin]; push_cast
  have hleft : (∏ k : Fin n, (branchCount γ Θ N k : ℝ)) ≤ (2 : ℝ) ^ (Θ * (N : ℝ)) := by
    simpa [Fintype.card_pi] using card_gremIndex_le hγ_sum (Θ := Θ) N
  have hprod : ∏ j : Fin (n - m), (branchCount γ Θ N ⟨m + j.1, by omega⟩ : ℝ) ≤
      ∏ j : Fin (n - m), (2 : ℝ) ^ (γ ⟨m + j.1, by omega⟩ * Θ * (N : ℝ)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ by
      rw [branchCount_def]; exact Nat.floor_le (by positivity)
  have hsum_split : (∑ j : Fin m, γ (Fin.castLE hm j)) +
      (∑ j : Fin (n - m), γ ⟨m + j.1, by omega⟩) = 1 := by
    let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hm))
    exact (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun j _ ↦ congrArg γ (Fin.ext (by simp [e])))
      (Finset.sum_congr rfl fun j _ ↦ congrArg γ (Fin.ext (by simp [e])))).trans
      (((Fintype.sum_sum_type fun x ↦ γ (e x)).symm.trans (e.sum_comp γ)).trans hγ_sum)
  refine (mul_le_mul hleft hprod (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_sum_of_pos (by norm_num), ← Real.rpow_add (by norm_num),
    Real.rpow_def_of_pos (by norm_num), entropicBound_def]
  congr 1
  rw [show (∑ j : Fin (n - m), γ ⟨m + j.1, by omega⟩ * Θ * (N : ℝ)) =
      (∑ j : Fin (n - m), γ ⟨m + j.1, by omega⟩) * (Θ * (N : ℝ)) by
        simp_rw [mul_assoc, ← Finset.sum_mul],
    show ∑ j : Fin (n - m), γ ⟨m + j.1, by omega⟩ =
      1 - ∑ j : Fin m, γ (Fin.castLE hm j) from by linarith]
  ring

private lemma le_of_lt_inv_mul_log {p : ℝ≥0∞} {m : ℕ} {r : ℝ}
    (h : -(r : EReal) < (((((m + 1 : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) : EReal) * ENNReal.log p) :
    ENNReal.ofReal (Real.exp (-((m + 1 : ℝ) * r))) ≤ p := by
  rw [← EReal.exp_coe, ← ENNReal.log_le_log_iff, EReal.log_exp]
  induction hlog : ENNReal.log p with
  | bot =>
    rw [hlog, EReal.mul_bot_of_pos (EReal.coe_pos.2 (by positivity))] at h
    exact absurd h (not_lt_of_ge bot_le)
  | top => exact le_top
  | coe x =>
    rw [hlog, ← EReal.coe_mul, ← EReal.coe_neg, EReal.coe_lt_coe_iff] at h
    rw [EReal.coe_le_coe_iff]
    have h1 : -r < (m + 1 : ℝ)⁻¹ * x := by simpa using h
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < m + 1)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2; linarith

private lemma sanov_isOpen_eventually_ge {E : Type*} [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : ProbabilityMeasure E)
    {G : Set (ProbabilityMeasure E)} (hG : IsOpen G) {ν : ProbabilityMeasure E} (hν : ν ∈ G)
    {a : ℝ} (ha : TauCeti.Probability.sanovRate μ ν < ENNReal.ofReal a) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
      ENNReal.ofReal (Real.exp (-((N : ℝ) * a))) ≤
        ((Measure.pi fun _ : Fin N ↦ (μ : Measure E)).map
          TauCeti.Probability.empiricalMeasureOfFintype) G := by
  have ha_pos : 0 < a := by
    by_contra! hle
    rw [ENNReal.ofReal_eq_zero.2 hle] at ha
    exact absurd ha (not_lt_of_ge bot_le)
  have hlt_inf : -(a : EReal) < -((⨅ τ ∈ G, TauCeti.Probability.sanovRate μ τ : ℝ≥0∞) : EReal) :=
    EReal.neg_lt_neg_iff.2 <| lt_of_le_of_lt
      (EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf₂_le ν hν))
      ((EReal.coe_ennreal_lt_coe_ennreal_iff.2 ha).trans_eq
        (by rw [EReal.coe_ennreal_ofReal, max_eq_left ha_pos.le]))
  obtain ⟨M, hM⟩ := eventually_atTop.1
    ((eventually_lt_of_lt_liminf
      (hlt_inf.trans_le (TauCeti.Probability.le_liminf_empiricalMeasure_isOpen μ hG))).mono
      fun m hm ↦ le_of_lt_inv_mul_log hm)
  exact eventually_atTop.2 ⟨M + 1, fun N hN ⟨hNz⟩ ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hNz
    simpa [Nat.succ_eq_add_one] using hM m (by omega)⟩

private lemma klDiv_lt_of_strict_fin {n : ℕ} {γ : Fin n → ℝ} (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (μ : Fin n → ProbabilityMeasure ℝ) {ν : ProbabilityMeasure (Fin n → ℝ)}
    (hν_strict : ∀ k : Fin n,
      klDiv (prefixMarginal (k.1 + 1) k.isLt ν : Measure (Fin (k.1 + 1) → ℝ))
        (prefixMarginal (k.1 + 1) k.isLt (prodMeasure μ) : Measure (Fin (k.1 + 1) → ℝ)) <
        ENNReal.ofReal (entropicBound γ Θ (k.1 + 1) k.isLt)) :
    klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ)) <
      ENNReal.ofReal (Θ * Real.log 2) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; simp at hγ_sum
  obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := hν_strict (Fin.last n')
  change klDiv (prefixMarginal (n' + 1) le_rfl ν : Measure (Fin (n' + 1) → ℝ))
      (prefixMarginal (n' + 1) le_rfl (prodMeasure μ) : Measure (Fin (n' + 1) → ℝ)) <
    ENNReal.ofReal (entropicBound γ Θ (n' + 1) le_rfl) at h
  rwa [prefixMarginal_self, prefixMarginal_self, entropicBound_self γ Θ hγ_sum] at h

/-- Second-moment concentration lower bound for `gremCount` on an open neighborhood `U ⊆ V` of
a strictly interior measure `ν` in `entropicSet` (`main.tex:419-426`, `\eqref{concentration}`). -/
theorem gremCount_concentration {n : ℕ} {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k)
    (hγ_sum : ∑ k : Fin n, γ k = 1) {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    {ν : ProbabilityMeasure (Fin n → ℝ)}
    (hν_strict : ∀ k : Fin n,
      klDiv (prefixMarginal (k.1 + 1) k.isLt ν : Measure (Fin (k.1 + 1) → ℝ))
        (prefixMarginal (k.1 + 1) k.isLt (prodMeasure μ) : Measure (Fin (k.1 + 1) → ℝ)) <
        ENNReal.ofReal (entropicBound γ Θ (k.1 + 1) k.isLt))
    {V : Set (ProbabilityMeasure (Fin n → ℝ))} (hV_open : IsOpen V) (hν_V : ν ∈ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ProbabilityMeasure (Fin n → ℝ)), IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧
      ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop, ∀ [NeZero N],
        Real.exp ((N : ℝ) * (Θ * Real.log 2 -
          (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal - ε)) ≤
          (gremCount γ Θ X N U ω : ℝ) := by
  classical
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn ↦ by subst hn; simp at hγ_sum
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have hkl_full_lt := klDiv_lt_of_strict_fin hγ_sum μ hν_strict
  have hkl_full_ne : klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ)) ≠ ⊤ :=
    ne_top_of_lt hkl_full_lt
  let H : ℝ := (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal
  have hΘlog_pos : 0 < Θ * Real.log 2 := mul_pos hΘ (Real.log_pos (by norm_num))
  have hH_lt : H < Θ * Real.log 2 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hΘlog_pos, ENNReal.ofReal_toReal hkl_full_ne]
    exact hkl_full_lt
  let D : Fin n → ℝ := fun j ↦
    (klDiv (prefixMarginal (j.1 + 1) j.isLt ν : Measure (Fin (j.1 + 1) → ℝ))
      (prefixMarginal (j.1 + 1) j.isLt (prodMeasure μ) : Measure (Fin (j.1 + 1) → ℝ))).toReal
  let B : Fin n → ℝ := fun j ↦ entropicBound γ Θ (j.1 + 1) j.isLt
  have hB_pos : ∀ j : Fin n, 0 < B j := fun j ↦ by
    dsimp only [B]; rw [entropicBound_def]
    have hsum : 0 < ∑ r : Fin (j.1 + 1), γ (Fin.castLE j.isLt r) :=
      Finset.sum_pos (fun r _ ↦ hγ_pos _) ⟨⟨0, Nat.succ_pos j.1⟩, Finset.mem_univ _⟩
    exact mul_pos hΘlog_pos hsum
  have hD_lt : ∀ j : Fin n, D j < B j := fun j ↦ by
    rw [← ENNReal.ofReal_lt_ofReal_iff (hB_pos j),
      ENNReal.ofReal_toReal (ne_top_of_lt (hν_strict j))]
    exact hν_strict j
  let η₀ : ℝ := min (min (ε / 8) ((Θ * Real.log 2 - H) / 8))
    (Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦ (B j - D j) / 8)
  have hη₀_pos : 0 < η₀ := lt_min (lt_min (by positivity) (by linarith))
    ((Finset.lt_inf'_iff _).2 fun j _ ↦ by linarith [hD_lt j])
  have hη₀_le1 : η₀ ≤ min (ε / 8) ((Θ * Real.log 2 - H) / 8) := min_le_left _ _
  have hη₀_le2 : η₀ ≤ Finset.univ.inf' Finset.univ_nonempty fun j : Fin n ↦ (B j - D j) / 8 :=
    min_le_right _ _
  have hη₀_eps : 8 * η₀ ≤ ε := by linarith [hη₀_le1.trans (min_le_left _ _)]
  have hη₀_H : 8 * η₀ ≤ Θ * Real.log 2 - H := by linarith [hη₀_le1.trans (min_le_right _ _)]
  have hη₀_BD : ∀ j : Fin n, 8 * η₀ ≤ B j - D j := fun j ↦ by
    linarith [hη₀_le2.trans (Finset.inf'_le (fun r : Fin n ↦ (B r - D r) / 8) (Finset.mem_univ j))]
  obtain ⟨φ, hφ_norm, hφ_nu⟩ := exists_donskerVaradhan_bcf (prodMeasure μ) ν hkl_full_ne hη₀_pos
  have hf_ex : ∀ j : Fin n, ∃ f_tilde : (Fin (j.1 + 1) → ℝ) →ᵇ ℝ,
      (∀ u : Fin (j.1 + 1) → ℝ, Real.exp (f_tilde u) =
        ∫ v : Fin (n - (j.1 + 1)) → ℝ, Real.exp (φ (joinVec (j.1 + 1) j.isLt u v))
          ∂(Measure.pi fun r : Fin (n - (j.1 + 1)) ↦ (μ ⟨j.1 + 1 + r.1, by omega⟩ : Measure ℝ))) ∧
      ∫ u : Fin (j.1 + 1) → ℝ, f_tilde u
        ∂(prefixMarginal (j.1 + 1) j.isLt ν : Measure (Fin (j.1 + 1) → ℝ)) ≤ D j := fun j ↦ by
    obtain ⟨ft, hft1, hft2⟩ := condLogMGF_bcf μ φ hφ_norm (j.1 + 1) j.isLt
    exact ⟨ft, hft1, hft2 ν (ne_top_of_lt (hν_strict j))⟩
  choose f_tilde hf_eq hf_le using hf_ex
  let U_phi : Set (ProbabilityMeasure (Fin n → ℝ)) :=
    {τ | H - η₀ < ∫ x : Fin n → ℝ, φ x ∂(τ : Measure (Fin n → ℝ))}
  let U_ft : Fin n → Set (ProbabilityMeasure (Fin n → ℝ)) := fun j ↦
    {τ | ∫ u : Fin (j.1 + 1) → ℝ, f_tilde j u
      ∂(prefixMarginal (j.1 + 1) j.isLt τ : Measure (Fin (j.1 + 1) → ℝ)) < D j + η₀}
  let U : Set (ProbabilityMeasure (Fin n → ℝ)) := V ∩ U_phi ∩ ⋂ j : Fin n, U_ft j
  have hU_phi_open : IsOpen U_phi :=
    isOpen_Ioi.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ)
  have hU_ft_open : ∀ j : Fin n, IsOpen (U_ft j) := fun j ↦ isOpen_Iio.preimage
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (f_tilde j)).comp
      (continuous_prefixMarginal (j.1 + 1) j.isLt))
  have hU_open : IsOpen U := (hV_open.inter hU_phi_open).inter (isOpen_iInter_of_finite hU_ft_open)
  have hν_U : ν ∈ U := ⟨⟨hν_V, hφ_nu⟩, Set.mem_iInter.2 fun j ↦ (hf_le j).trans_lt (by linarith)⟩
  have hU_phi : ∀ τ ∈ U, H - η₀ ≤ ∫ x : Fin n → ℝ, φ x ∂(τ : Measure (Fin n → ℝ)) :=
    fun _ hτ ↦ hτ.1.2.le
  have hU_ft : ∀ j : Fin n, ∀ τ ∈ U,
      ∫ u : Fin (j.1 + 1) → ℝ, f_tilde j u
        ∂(prefixMarginal (j.1 + 1) j.isLt τ : Measure (Fin (j.1 + 1) → ℝ)) ≤ D j + η₀ :=
    fun j _ hτ ↦ (Set.mem_iInter.1 hτ.2 j).le
  have hsanov_rate : TauCeti.Probability.sanovRate (prodMeasure μ) ν < ENNReal.ofReal (H + η₀) := by
    rw [TauCeti.Probability.sanovRate_def, ENNReal.lt_ofReal_iff_toReal_lt hkl_full_ne]
    dsimp only [H]; linarith
  have hsanov := sanov_isOpen_eventually_ge (prodMeasure μ) hU_open hν_U hsanov_rate
  let f : ProbabilityMeasure (Fin n → ℝ) → ℝ := U.indicator 1
  have hf_meas : Measurable f := measurable_const.indicator hU_open.measurableSet
  let μ_emp (N : ℕ) [NeZero N] : Measure (ProbabilityMeasure (Fin n → ℝ)) :=
    (Measure.pi fun _ : Fin N ↦ (prodMeasure μ : Measure (Fin n → ℝ))).map
      TauCeti.Probability.empiricalMeasureOfFintype
  let Z (N : ℕ) [NeZero N] (α : GremIndex γ Θ N) (ω : Ω) : ℝ := f (gremEmpirical γ Θ X N α ω)
  have hZ_aesm : ∀ (N : ℕ) [NeZero N] (α : GremIndex γ Θ N), AEStronglyMeasurable (Z N α) P :=
    fun N _ α ↦ (hf_meas.comp_aemeasurable
      (hasLaw_gremEmpirical μ hX_ind hX_law N α).aemeasurable).aestronglyMeasurable
  have hZ_memLp : ∀ (N : ℕ) [NeZero N] (α : GremIndex γ Θ N), MemLp (Z N α) 2 P :=
    fun N _ α ↦ (eLpNorm_le_of_ae_bound (C := 1) (hZ_aesm N α) (ae_of_all _ fun ω ↦ by
      by_cases h : gremEmpirical γ Θ X N α ω ∈ U <;> simp [Z, f, h])).trans_lt (by
      rw [measure_univ, ENNReal.one_rpow, one_mul, ENNReal.ofReal_one]; exact ENNReal.one_lt_top)
  have hEZ : ∀ (N : ℕ) [NeZero N] (α : GremIndex γ Θ N), P[Z N α] = (μ_emp N U).toReal :=
    fun N _ α ↦ by
      change P[f ∘ gremEmpirical γ Θ X N α] = (μ_emp N U).toReal
      rw [(hasLaw_gremEmpirical μ hX_ind hX_law N α).integral_comp hf_meas.aestronglyMeasurable]
      simpa only [f, Measure.real_def] using
        integral_indicator_one (μ := μ_emp N) hU_open.measurableSet
  have hEM : ∀ (N : ℕ) [NeZero N],
      P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] =
        (Fintype.card (GremIndex γ Θ N) : ℝ) * (μ_emp N U).toReal := fun N _ ↦ by
    simp_rw [gremCount_eq_sum_indicator]
    rw [integral_finsetSum _ fun α _ ↦ (hZ_memLp N α).integrable one_le_two]
    rw [Finset.sum_congr rfl fun α _ ↦ hEZ N α, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hM_memLp : ∀ (N : ℕ) [NeZero N],
      MemLp (fun ω ↦ (gremCount γ Θ X N U ω : ℝ)) 2 P := fun N _ ↦ by
    simp_rw [gremCount_eq_sum_indicator]
    exact memLp_finsetSum Finset.univ fun α _ ↦ hZ_memLp N α
  let C_var : ℝ := 4 * 2 ^ n + 4 * (n : ℝ) * 2 ^ (2 * n)
  let E_bad : ℕ → Set Ω := fun N ↦ if hN : NeZero N then
    {ω | P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)] / 2 ≤
      |(gremCount γ Θ X N U ω : ℝ) - P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)]|} else ∅
  have hE_bound : ∀ᶠ N : ℕ in atTop,
      P (E_bad N) ≤ ENNReal.ofReal (C_var * Real.exp (-(N : ℝ) * η₀)) := by
    refine hsanov.mono fun N hN ↦ ?_
    by_cases hN0 : NeZero N
    · have hcov_pt : ∀ p : GremIndex γ Θ N × GremIndex γ Θ N,
          cov[Z N p.1, Z N p.2; P] ≤
            (if p.1 = p.2 then (μ_emp N U).toReal else 0) +
              ∑ j : Fin n, if ∀ r : Fin (j.1 + 1),
                  p.1 (Fin.castLE j.isLt r) = p.2 (Fin.castLE j.isLt r)
                then Real.exp (-((N : ℝ) * (2 * H - D j - 3 * η₀))) else 0 := fun p ↦ by
        have hsum_nn : 0 ≤ ∑ j : Fin n, if ∀ r : Fin (j.1 + 1),
            p.1 (Fin.castLE j.isLt r) = p.2 (Fin.castLE j.isLt r)
            then Real.exp (-((N : ℝ) * (2 * H - D j - 3 * η₀))) else 0 :=
          Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
        by_cases heq : p.1 = p.2
        · have hsq : Z N p.1 * Z N p.2 = Z N p.1 := funext fun ω ↦ by
            rw [Pi.mul_apply, heq]
            by_cases h : gremEmpirical γ Θ X N p.2 ω ∈ U <;> simp [Z, f, h]
          rw [covariance_eq_sub (hZ_memLp N p.1) (hZ_memLp N p.2), hsq, hEZ N p.1, hEZ N p.2]
          have hite : (if p.1 = p.2 then (μ_emp N U).toReal else 0) = (μ_emp N U).toReal :=
            ite_eq_left_iff.2 fun h ↦ absurd heq h
          rw [hite]
          nlinarith [ENNReal.toReal_nonneg (a := μ_emp N U), hsum_nn]
        · have hS_ne : (Finset.univ.filter fun k : Fin n ↦ p.1 k ≠ p.2 k).Nonempty := by
            obtain ⟨k, hk⟩ := Function.ne_iff.1 heq
            exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
          let S_diff := Finset.univ.filter fun k : Fin n ↦ p.1 k ≠ p.2 k
          let k₀ := S_diff.min' hS_ne
          have hk₀_ne : p.1 k₀ ≠ p.2 k₀ := (Finset.mem_filter.1 (Finset.min'_mem S_diff hS_ne)).2
          rcases Nat.eq_zero_or_pos k₀.1 with hk0 | hkpos
          · have h0 : p.1 ⟨0, hn_pos⟩ ≠ p.2 ⟨0, hn_pos⟩ := by
              rwa [show (⟨0, hn_pos⟩ : Fin n) = k₀ from Fin.ext hk0.symm]
            have hind := (indepFun_gremEmpirical_of_zero_ne hn_pos hX_ind
              (fun node ↦ (hX_law node).aemeasurable) h0).comp hf_meas hf_meas
            have hcov0 : cov[Z N p.1, Z N p.2; P] = 0 :=
              hind.covariance_eq_zero (hZ_memLp N p.1) (hZ_memLp N p.2)
            rw [hcov0]
            simp only [heq, ↓reduceIte, zero_add]
            exact hsum_nn
          · let j : Fin n := ⟨k₀.1 - 1, by omega⟩
            have hj_lt : j.1 + 1 < n := by dsimp only [j]; omega
            have h_eq : ∀ r : Fin (j.1 + 1),
                p.1 (Fin.castLE hj_lt.le r) = p.2 (Fin.castLE hj_lt.le r) := fun r ↦ by
              by_contra hcon
              have hle := Finset.min'_le S_diff (Fin.castLE hj_lt.le r)
                (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcon⟩)
              have h1 : k₀.1 ≤ r.1 := Fin.val_le_of_le hle
              have h2 : r.1 < j.1 + 1 := r.isLt
              dsimp only [j] at h2; omega
            have h_ne : p.1 ⟨j.1 + 1, hj_lt⟩ ≠ p.2 ⟨j.1 + 1, hj_lt⟩ := by
              rwa [show (⟨j.1 + 1, hj_lt⟩ : Fin n) = k₀ from Fin.ext (by dsimp only [j]; omega)]
            have hprob := pair_prob_le_of_first_diff μ hX_ind hX_law hj_lt h_eq h_ne φ (f_tilde j)
              (hf_eq j) hφ_norm hU_phi (hU_ft j)
            let A := {ω | gremEmpirical γ Θ X N p.1 ω ∈ U ∧ gremEmpirical γ Θ X N p.2 ω ∈ U}
            let B_set := toMeasurable P A
            have hB_meas : MeasurableSet B_set := measurableSet_toMeasurable P A
            have hmul_le : ∀ ω, (Z N p.1 * Z N p.2) ω ≤ B_set.indicator (1 : Ω → ℝ) ω :=
              fun ω ↦ by
                by_cases hA : ω ∈ A
                · have hB := subset_toMeasurable P A hA
                  dsimp only [Pi.mul_apply, Z, f]
                  rw [Set.indicator_of_mem hA.1, Set.indicator_of_mem hA.2,
                    Set.indicator_of_mem hB]
                  simp only [Pi.one_apply, mul_one, le_rfl]
                · have h0 : (Z N p.1 * Z N p.2) ω = 0 := by
                    by_cases h1 : gremEmpirical γ Θ X N p.1 ω ∈ U
                    · have h2 : gremEmpirical γ Θ X N p.2 ω ∉ U := fun h2 ↦ hA ⟨h1, h2⟩
                      dsimp only [Pi.mul_apply, Z, f]
                      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, mul_zero]
                    · dsimp only [Pi.mul_apply, Z, f]
                      rw [Set.indicator_of_notMem h1, zero_mul]
                  rw [h0]
                  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
            have hP_mul : P[Z N p.1 * Z N p.2] ≤ (P A).toReal := by
              refine (integral_mono ((hZ_memLp N p.1).integrable_mul (hZ_memLp N p.2))
                ((integrable_const (1 : ℝ)).indicator hB_meas) hmul_le).trans_eq ?_
              rw [← Pi.one_def (M := fun _ : Ω ↦ ℝ), integral_indicator_one hB_meas,
                Measure.real_def, measure_toMeasurable]
            have hP_toReal : (P A).toReal ≤ Real.exp (-((N : ℝ) * (2 * H - D j - 3 * η₀))) :=
              (ENNReal.toReal_mono ENNReal.ofReal_ne_top (by
                simpa [A, show 2 * (H - η₀) - (D j + η₀) = 2 * H - D j - 3 * η₀ by ring] using
                  hprob)).trans_eq (ENNReal.toReal_ofReal (Real.exp_pos _).le)
            have hcov_j : cov[Z N p.1, Z N p.2; P] ≤
                Real.exp (-((N : ℝ) * (2 * H - D j - 3 * η₀))) := by
              rw [covariance_eq_sub (hZ_memLp N p.1) (hZ_memLp N p.2), hEZ N p.1, hEZ N p.2]
              linarith [hP_mul, hP_toReal, mul_nonneg (ENNReal.toReal_nonneg (a := μ_emp N U))
                (ENNReal.toReal_nonneg (a := μ_emp N U))]
            simp only [heq, ↓reduceIte, zero_add]
            refine hcov_j.trans (by
              simpa [h_eq] using Finset.single_le_sum (f := fun s : Fin n ↦
                if ∀ r : Fin (s.1 + 1), p.1 (Fin.castLE s.isLt r) = p.2 (Fin.castLE s.isLt r)
                then Real.exp (-((N : ℝ) * (2 * H - D s - 3 * η₀))) else 0)
                (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ j))
      have hVar_le : Var[fun ω ↦ (gremCount γ Θ X N U ω : ℝ); P] ≤
          P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] +
            ∑ j : Fin n, Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) *
              Real.exp (-((N : ℝ) * η₀)) := by
        have hVar_eq : Var[fun ω ↦ (gremCount γ Θ X N U ω : ℝ); P] =
            ∑ p : GremIndex γ Θ N × GremIndex γ Θ N, cov[Z N p.1, Z N p.2; P] := by
          simp_rw [gremCount_eq_sum_indicator]
          rw [variance_fun_sum fun α ↦ hZ_memLp N α, Fintype.sum_prod_type]
        rw [hVar_eq]
        refine (Finset.sum_le_sum fun p _ ↦ hcov_pt p).trans ?_
        rw [Finset.sum_add_distrib]
        refine add_le_add (le_of_eq ?_) ?_
        · rw [Fintype.sum_prod_type]
          simp [Finset.sum_ite_eq, hEM N]
        · rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          refine ((mul_le_mul_of_nonneg_right
            (card_pair_prefix_eq_le hγ_sum Θ N (j.1 + 1) j.isLt) (Real.exp_pos _).le)).trans ?_
          rw [← Real.exp_add, ← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hN0_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
          have h5 : η₀ ≤ B j - D j - 5 * η₀ := by linarith [hη₀_BD j]
          nlinarith [show (N : ℝ) * (2 * Θ * Real.log 2 - B j) +
            -((N : ℝ) * (2 * H - D j - 3 * η₀)) =
              (N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀)) - (N : ℝ) * (B j - D j - 5 * η₀) by ring]
      have hp_lb : Real.exp (-((N : ℝ) * (H + η₀))) ≤ (μ_emp N U).toReal := by
        rw [← ENNReal.toReal_ofReal (Real.exp_pos (-((N : ℝ) * (H + η₀)))).le]
        exact ENNReal.toReal_mono (measure_ne_top _ _) hN
      have hcard_lb : (2⁻¹ : ℝ) ^ n * Real.exp ((N : ℝ) * (Θ * Real.log 2)) ≤
          (Fintype.card (GremIndex γ Θ N) : ℝ) := by
        have hc := le_card_gremIndex (fun k ↦ (hγ_pos k).le) hγ_sum hΘ.le N
        rw [Real.rpow_def_of_pos (by norm_num)] at hc
        simpa [mul_comm, mul_assoc, mul_left_comm] using hc
      have hEM_lb : (2⁻¹ : ℝ) ^ n * Real.exp ((N : ℝ) * (Θ * Real.log 2 - H - η₀)) ≤
          P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] := by
        rw [hEM N]
        refine (mul_le_mul hcard_lb hp_lb (Real.exp_pos _).le (by positivity)).trans_eq' ?_
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hEM_pos : 0 < P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] :=
        lt_of_lt_of_le (by positivity) hEM_lb
      have hcheb := meas_ge_le_variance_div_sq (hM_memLp N) (half_pos hEM_pos)
      have hcheb' : P (E_bad N) ≤ ENNReal.ofReal (
          Var[fun ω ↦ (gremCount γ Θ X N U ω : ℝ); P] /
            (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] / 2) ^ 2) := by
        simpa only [E_bad, hN0, ↓reduceDIte] using hcheb
      refine hcheb'.trans (ENNReal.ofReal_le_ofReal ?_)
      have hN0_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      have hEM_lb2 : (2⁻¹ : ℝ) ^ n * Real.exp ((N : ℝ) * η₀) ≤
          P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] := by
        refine le_trans ?_ hEM_lb
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
        nlinarith [hη₀_H]
      have hinv_2n : ((2⁻¹ : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ n := by rw [inv_pow, inv_inv]
      have hterm1 : 4 / P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] ≤
          4 * 2 ^ n * Real.exp (-((N : ℝ) * η₀)) := by
        have h1 : 4 / P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] ≤
            4 / ((2⁻¹ : ℝ) ^ n * Real.exp ((N : ℝ) * η₀)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hEM_lb2
        refine h1.trans_eq ?_
        rw [div_eq_mul_inv, mul_inv, hinv_2n, ← Real.exp_neg]; ring
      have hterm2 : 4 * (∑ j : Fin n, Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) *
            Real.exp (-((N : ℝ) * η₀))) / (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)]) ^ 2 ≤
          4 * (n : ℝ) * 2 ^ (2 * n) * Real.exp (-((N : ℝ) * η₀)) := by
        have hsq_lb : ((2⁻¹ : ℝ) ^ n) ^ 2 * Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) ≤
            (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)]) ^ 2 := by
          have hsq := pow_le_pow_left₀ (by positivity) hEM_lb 2
          rwa [mul_pow, ← Real.exp_nat_mul, show (2 : ℕ) * ((N : ℝ) * (Θ * Real.log 2 - H - η₀)) =
            (N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀)) by push_cast; ring] at hsq
        have hsum_eq : ∑ j : Fin n, Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) *
              Real.exp (-((N : ℝ) * η₀)) =
            (n : ℝ) * (Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) *
              Real.exp (-((N : ℝ) * η₀))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [hsum_eq]
        refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_lb).trans_eq ?_
        have hpow_eq : (2 : ℝ) ^ (2 * n) * ((2⁻¹ : ℝ) ^ n) ^ 2 = 1 := by
          rw [← pow_mul, mul_comm n 2, ← mul_pow]; norm_num
        calc 4 * ((n : ℝ) * (Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) *
              Real.exp (-((N : ℝ) * η₀)))) /
            (((2⁻¹ : ℝ) ^ n) ^ 2 * Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))))
            = 4 * (n : ℝ) * 1 * Real.exp (-((N : ℝ) * η₀)) / ((2⁻¹ : ℝ) ^ n) ^ 2 := by
              field_simp
          _ = 4 * (n : ℝ) * ((2 : ℝ) ^ (2 * n) * ((2⁻¹ : ℝ) ^ n) ^ 2) *
              Real.exp (-((N : ℝ) * η₀)) / ((2⁻¹ : ℝ) ^ n) ^ 2 := by rw [hpow_eq]
          _ = 4 * (n : ℝ) * 2 ^ (2 * n) * Real.exp (-((N : ℝ) * η₀)) := by
              field_simp
      calc Var[fun ω ↦ (gremCount γ Θ X N U ω : ℝ); P] /
            (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] / 2) ^ 2
          = 4 * Var[fun ω ↦ (gremCount γ Θ X N U ω : ℝ); P] /
              (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)]) ^ 2 := by ring
        _ ≤ 4 * (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] +
              ∑ j : Fin n, Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) *
                Real.exp (-((N : ℝ) * η₀))) / (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)]) ^ 2 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hVar_le (by norm_num))
              (sq_nonneg _)
        _ = 4 / P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)] +
              4 * (∑ j : Fin n, Real.exp ((N : ℝ) * (2 * (Θ * Real.log 2 - H - η₀))) *
                Real.exp (-((N : ℝ) * η₀))) / (P[fun ω ↦ (gremCount γ Θ X N U ω : ℝ)]) ^ 2 := by
            field_simp
        _ ≤ 4 * 2 ^ n * Real.exp (-((N : ℝ) * η₀)) +
              4 * (n : ℝ) * 2 ^ (2 * n) * Real.exp (-((N : ℝ) * η₀)) := add_le_add hterm1 hterm2
        _ = C_var * Real.exp (-(N : ℝ) * η₀) := by
            dsimp only [C_var]; rw [show -(N : ℝ) * η₀ = -((N : ℝ) * η₀) by ring]; ring
    · simp [E_bad, hN0]
  have hN_pow : ∀ᶠ N : ℕ in atTop,
      Real.exp (-((N : ℝ) * η₀)) ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
    have htend : Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) * η₀))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        Tendsto.atTop_mul_const hη₀_pos tendsto_natCast_atTop_atTop
    exact htend.eventually (Iic_mem_nhds (by positivity))
  refine ⟨U, hU_open, hν_U, Set.inter_subset_left.trans Set.inter_subset_left, ?_⟩
  filter_upwards [ae_eventually_notMem_of_exp_decay E_bad hη₀_pos hE_bound] with ω hω
  filter_upwards [hω, hsanov, hN_pow] with N hN_not hN_sanov hN_exp hN0
  have hnot : ¬ P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)] / 2 ≤
      |(gremCount γ Θ X N U ω : ℝ) - P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)]| := by
    simpa only [E_bad, hN0, ↓reduceDIte, Set.mem_ofPred_eq] using hN_not
  have hlt_abs : |(gremCount γ Θ X N U ω : ℝ) - P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)]| <
      P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)] / 2 := lt_of_not_ge hnot
  have hM_half : P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)] / 2 ≤ (gremCount γ Θ X N U ω : ℝ) := by
    linarith [(abs_lt.1 hlt_abs).1]
  have hp_lb : Real.exp (-((N : ℝ) * (H + η₀))) ≤ (μ_emp N U).toReal := by
    rw [← ENNReal.toReal_ofReal (Real.exp_pos (-((N : ℝ) * (H + η₀)))).le]
    exact ENNReal.toReal_mono (measure_ne_top _ _) hN_sanov
  have hcard_lb : (2⁻¹ : ℝ) ^ n * Real.exp ((N : ℝ) * (Θ * Real.log 2)) ≤
      (Fintype.card (GremIndex γ Θ N) : ℝ) := by
    have hc := le_card_gremIndex (fun k ↦ (hγ_pos k).le) hγ_sum hΘ.le N
    rw [Real.rpow_def_of_pos (by norm_num)] at hc
    simpa [mul_comm, mul_assoc, mul_left_comm] using hc
  have hEM_lb : (2⁻¹ : ℝ) ^ n * Real.exp ((N : ℝ) * (Θ * Real.log 2 - H - η₀)) ≤
      P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)] := by
    rw [hEM N]
    refine (mul_le_mul hcard_lb hp_lb (Real.exp_pos _).le (by positivity)).trans_eq' ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hhalf_lb : (2⁻¹ : ℝ) ^ (n + 1) * Real.exp ((N : ℝ) * (Θ * Real.log 2 - H - η₀)) ≤
      P[fun ω' ↦ (gremCount γ Θ X N U ω' : ℝ)] / 2 := by
    rw [pow_succ', div_eq_inv_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hEM_lb (by positivity)
  refine (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith :
    Θ * Real.log 2 - H - ε ≤ Θ * Real.log 2 - H - 2 * η₀) (Nat.cast_nonneg N))).trans ?_
  refine (le_trans ?_ (hhalf_lb.trans hM_half))
  rw [show (N : ℝ) * (Θ * Real.log 2 - H - 2 * η₀) =
      -((N : ℝ) * η₀) + (N : ℝ) * (Θ * Real.log 2 - H - η₀) by ring, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hN_exp (Real.exp_pos _).le

/-- Almost-sure lower bound in the Boltzmann–Gibbs principle (`main.tex:427-440`). -/
theorem ae_eventually_le_gremFreeEnergy {n : ℕ} {γ : Fin n → ℝ}
    (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    {Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ} (hΦ : Continuous Φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
        Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal) '' entropicSet γ Θ μ) +
        Θ * Real.log 2 - ε ≤ gremFreeEnergy γ Θ Φ X N ω := by
  classical
  let F : ProbabilityMeasure (Fin n → ℝ) → ℝ := fun ν ↦
    Φ ν - (klDiv (ν : Measure (Fin n → ℝ)) (prodMeasure μ : Measure (Fin n → ℝ))).toReal
  obtain ⟨ν_star, hν_star_mem, hν_star_max⟩ := exists_maximizer_entropicSet hγ_sum Θ μ hΦ
  have hS_eq : sSup (F '' entropicSet γ Θ μ) = F ν_star :=
    le_antisymm (csSup_le (Set.Nonempty.image F ⟨ν_star, hν_star_mem⟩)
        fun _ ⟨_, hτ, hEq⟩ ↦ hEq ▸ hν_star_max hτ)
      (le_csSup ⟨F ν_star, fun _ ⟨_, hτ, hEq⟩ ↦ hEq ▸ hν_star_max hτ⟩ ⟨ν_star, hν_star_mem, rfl⟩)
  let seq : ℕ → Set.Icc (0 : ℝ) 1 := fun m ↦
    ⟨((m + 2 : ℕ) : ℝ)⁻¹, by positivity, inv_le_one_of_one_le₀ (by norm_cast; omega)⟩
  have hseq_val : (fun m : ℕ ↦ (seq m : ℝ)) = fun m ↦ ((m + 2 : ℕ) : ℝ)⁻¹ := rfl
  have hseq_tendsto : Tendsto seq atTop (𝓝 ⟨0, le_rfl, zero_le_one⟩) := by
    rw [tendsto_subtype_rng, hseq_val]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
  have hF_tendsto : Tendsto (fun m : ℕ ↦
      F (mixProbMeasure (seq m).1 (seq m).2.1 (seq m).2.2 (prodMeasure μ) ν_star))
      atTop (𝓝 (F ν_star)) :=
    ((hΦ.tendsto ν_star).comp
      ((tendsto_mixProbMeasure_right (prodMeasure μ) ν_star).comp hseq_tendsto)).sub
      ((tendsto_klDiv_mixProbMeasure (prodMeasure μ) ν_star
        (klDiv_ne_top_of_mem_entropicSet hγ_sum hν_star_mem)).comp hseq_tendsto)
  obtain ⟨m, hm_gt⟩ := (hF_tendsto.eventually (Ioi_mem_nhds (by linarith :
    F ν_star - ε / 3 < F ν_star))).exists
  let a : ℝ := (seq m).1
  have ha₀ : 0 < a := by dsimp only [a, seq]; positivity
  have ha₁ : a < 1 := by
    dsimp only [a, seq]; exact inv_lt_one_of_one_lt₀ (by norm_cast; omega)
  let ν_a : ProbabilityMeasure (Fin n → ℝ) :=
    mixProbMeasure a ha₀.le ha₁.le (prodMeasure μ) ν_star
  have hν_a_strict : ∀ k : Fin n,
      klDiv (prefixMarginal (k.1 + 1) k.isLt ν_a : Measure (Fin (k.1 + 1) → ℝ))
        (prefixMarginal (k.1 + 1) k.isLt (prodMeasure μ) : Measure (Fin (k.1 + 1) → ℝ)) <
        ENNReal.ofReal (entropicBound γ Θ (k.1 + 1) k.isLt) := fun k ↦
    klDiv_prefixMarginal_mixProbMeasure_lt hΘ hγ_pos μ hν_star_mem ha₀ ha₁ (Nat.succ_pos k.1)
      k.isLt
  let V : Set (ProbabilityMeasure (Fin n → ℝ)) := Φ ⁻¹' Set.Ioi (Φ ν_a - ε / 3)
  have hν_a_V : ν_a ∈ V := by change Φ ν_a - ε / 3 < Φ ν_a; linarith
  obtain ⟨U, _, _, hUV, hconc⟩ := gremCount_concentration hγ_pos hγ_sum hΘ μ hX_ind hX_law
    hν_a_strict (isOpen_Ioi.preimage hΦ) hν_a_V (by positivity : 0 < ε / 3)
  filter_upwards [hconc] with ω hω
  filter_upwards [hω, eventually_ge_atTop 1] with N hN_conc hN1
  have hN0 : 0 < N := hN1; let _ : NeZero N := ⟨hN0.ne'⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  rw [hS_eq, gremFreeEnergy_pos γ Θ Φ X hN0 ω]
  let S_filt := Finset.univ.filter fun α : GremIndex γ Θ N ↦ gremEmpirical γ Θ X N α ω ∈ U
  have hcount_eq : (S_filt.card : ℝ) = (gremCount γ Θ X N U ω : ℝ) := by
    rw [gremCount_def, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
    congr 2; ext α; simp [S_filt]
  have hsum_filt : Real.exp ((N : ℝ) * (F ν_star + Θ * Real.log 2 - ε)) ≤
      ∑ α ∈ S_filt, Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) := by
    have hterm : ∑ α ∈ S_filt, Real.exp ((N : ℝ) * (Φ ν_a - ε / 3)) ≤
        ∑ α ∈ S_filt, Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) :=
      Finset.sum_le_sum fun α hα ↦ Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
        (hUV (Finset.mem_filter.1 hα).2).le hN_pos.le)
    rw [Finset.sum_const, nsmul_eq_mul, hcount_eq] at hterm
    have hexp_ge : Real.exp ((N : ℝ) * (F ν_star + Θ * Real.log 2 - ε)) ≤
        Real.exp ((N : ℝ) * (Θ * Real.log 2 - (klDiv (ν_a : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal - ε / 3)) *
          Real.exp ((N : ℝ) * (Φ ν_a - ε / 3)) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by
        have hm' : F ν_star - ε / 3 < F ν_a := hm_gt
        dsimp only [F, ν_a, a] at hm' ⊢; linarith) hN_pos.le)
    exact hexp_ge.trans ((mul_le_mul_of_nonneg_right hN_conc (Real.exp_pos _).le).trans hterm)
  have hsum_all : Real.exp ((N : ℝ) * (F ν_star + Θ * Real.log 2 - ε)) ≤
      ∑ α : GremIndex γ Θ N, Real.exp ((N : ℝ) * Φ (gremEmpirical γ Θ X N α ω)) :=
    hsum_filt.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun _ _ _ ↦ (Real.exp_pos _).le)
  have hlog := Real.log_le_log (Real.exp_pos _) hsum_all
  rw [Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hN_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul] at hmul

/-- **Boltzmann–Gibbs principle for GREM approximations of TAP free energies** (`main.tex:342-353`,
`\eqref{GREM_TAP_free_energy_teor}`): for any continuous functional `Φ` on
`ProbabilityMeasure (Fin n → ℝ)`, `gremFreeEnergy γ Θ Φ X N` converges almost surely as `N → ∞`
to `sup_{ν ∈ K} (Φ ν - H(ν | μ)) + Θ * log 2`. -/
theorem boltzmannGibbsPrinciple
    {n : ℕ} {γ : Fin n → ℝ} (hγ_pos : ∀ k : Fin n, 0 < γ k) (hγ_sum : ∑ k : Fin n, γ k = 1)
    {Θ : ℝ} (hΘ : 0 < Θ) (μ : Fin n → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : GremNode n → Ω → ℝ} (hX_ind : iIndepFun X P)
    (hX_law : ∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P)
    {Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ} (hΦ : Continuous Φ) :
    ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ gremFreeEnergy γ Θ Φ X N ω) atTop
      (𝓝 (sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
        Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
          (prodMeasure μ : Measure (Fin n → ℝ))).toReal) '' entropicSet γ Θ μ) +
        Θ * Real.log 2)) := by
  let L : ℝ := sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
    Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
      (prodMeasure μ : Measure (Fin n → ℝ))).toReal) '' entropicSet γ Θ μ) + Θ * Real.log 2
  have hup : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
      gremFreeEnergy γ Θ Φ X N ω ≤ L + ((k + 1 : ℕ) : ℝ)⁻¹ :=
    ae_all_iff.2 fun k ↦ ae_eventually_gremFreeEnergy_le hγ_pos hγ_sum hΘ μ hX_ind hX_law hΦ
      (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹)
  have hlo : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ N : ℕ in atTop,
      L - ((k + 1 : ℕ) : ℝ)⁻¹ ≤ gremFreeEnergy γ Θ Φ X N ω :=
    ae_all_iff.2 fun k ↦ ae_eventually_le_gremFreeEnergy hγ_pos hγ_sum hΘ μ hX_ind hX_law hΦ
      (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹)
  filter_upwards [hup, hlo] with ω hω_up hω_lo
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have hk_inv : ((k + 1 : ℕ) : ℝ)⁻¹ < ε := by simpa [one_div] using hk
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hω_up k)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (hω_lo k)
  refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hN₂ N (le_trans (le_max_right N₁ N₂) hN)],
    by linarith [hN₁ N (le_trans (le_max_left N₁ N₂) hN)]⟩

/-- Canonical continuous-disorder non-vacuity witness on `n = 2`, `γ = ![1/2, 1/2]`, `Θ = 1`, with
independent standard Gaussian disorder `gaussianReal 0 1` on `GremNode 2 → ℝ` and non-constant
continuous observable `ν ↦ ∫ x, tanh (x 0 + x 1) ^ 2 ∂ν`, jointly inhabiting all hypotheses of
`boltzmannGibbsPrinciple`. -/
theorem exists_gremDisorder_witness :
    ∃ (n : ℕ) (γ : Fin n → ℝ) (Θ : ℝ) (μ : Fin n → ProbabilityMeasure ℝ)
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : GremNode n → Ω → ℝ) (Φ : ProbabilityMeasure (Fin n → ℝ) → ℝ),
      n = 2 ∧ (∀ k : Fin n, 0 < γ k) ∧ (∑ k : Fin n, γ k = 1) ∧ 0 < Θ ∧
        iIndepFun X P ∧ (∀ node : GremNode n, HasLaw (X node) (μ node.1 : Measure ℝ) P) ∧
        Continuous Φ ∧ (∃ ν₁ ν₂ : ProbabilityMeasure (Fin n → ℝ), Φ ν₁ ≠ Φ ν₂) ∧
        ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ gremFreeEnergy γ Θ Φ X N ω) atTop
          (𝓝 (sSup ((fun ν : ProbabilityMeasure (Fin n → ℝ) ↦
            Φ ν - (klDiv (ν : Measure (Fin n → ℝ))
              (prodMeasure μ : Measure (Fin n → ℝ))).toReal) '' entropicSet γ Θ μ) +
            Θ * Real.log 2)) := by
  let γ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hγ_pos : ∀ k : Fin 2, 0 < γ k := fun k ↦ by fin_cases k <;> norm_num [γ]
  have hγ_sum : ∑ k : Fin 2, γ k = 1 := by norm_num [γ, Fin.sum_univ_two]
  let μ : Fin 2 → ProbabilityMeasure ℝ := fun _ ↦ ⟨gaussianReal 0 1, inferInstance⟩
  let P : Measure (GremNode 2 → ℝ) := Measure.infinitePi fun _ : GremNode 2 ↦ gaussianReal 0 1
  let X : GremNode 2 → (GremNode 2 → ℝ) → ℝ := fun node ω ↦ ω node
  have hX_ind : iIndepFun X P :=
    iIndepFun_infinitePi (X := fun (_ : GremNode 2) (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hX_law : ∀ node : GremNode 2, HasLaw (X node) (μ node.1 : Measure ℝ) P := fun node ↦
    ⟨(measurable_pi_apply node).aemeasurable,
      Measure.infinitePi_map_eval (fun _ : GremNode 2 ↦ gaussianReal 0 1) node⟩
  have h_tanh_le : ∀ y : ℝ, ‖Real.tanh y ^ 2‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.tanh_eq_sinh_div_cosh, div_pow,
      div_le_one (sq_pos_of_pos (Real.cosh_pos y))]
    linarith [Real.cosh_sq_sub_sinh_sq y]
  have h_cont : Continuous fun x : Fin 2 → ℝ ↦ Real.tanh (x 0 + x 1) ^ 2 := by
    simp_rw [Real.tanh_eq_sinh_div_cosh]
    exact ((Real.continuous_sinh.comp ((continuous_apply 0).add (continuous_apply 1))).div
      (Real.continuous_cosh.comp ((continuous_apply 0).add (continuous_apply 1)))
      fun x ↦ (Real.cosh_pos _).ne').pow 2
  let φ₀ : (Fin 2 → ℝ) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Fin 2 → ℝ ↦ Real.tanh (x 0 + x 1) ^ 2) h_cont 1 fun x ↦ h_tanh_le (x 0 + x 1)
  let Φ : ProbabilityMeasure (Fin 2 → ℝ) → ℝ := fun ν ↦ ∫ x : Fin 2 → ℝ, φ₀ x ∂(ν : Measure _)
  have hΦ_cont : Continuous Φ :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ₀
  let ν₁ : ProbabilityMeasure (Fin 2 → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  let ν₂ : ProbabilityMeasure (Fin 2 → ℝ) := ⟨Measure.dirac (fun _ ↦ 1), inferInstance⟩
  have hΦ_ne : Φ ν₁ ≠ Φ ν₂ := by
    have h1 : Φ ν₁ = 0 := by
      change ∫ x : Fin 2 → ℝ, φ₀ x ∂Measure.dirac 0 = 0
      rw [integral_dirac]; simp [φ₀]
    have h2 : 0 < Φ ν₂ := by
      change 0 < ∫ x : Fin 2 → ℝ, φ₀ x ∂Measure.dirac (fun _ ↦ 1)
      rw [integral_dirac]
      simp only [φ₀, BoundedContinuousFunction.coe_ofNormedAddCommGroup, one_add_one_eq_two]
      have hsinh_pos : 0 < Real.sinh 2 := by
        rw [Real.sinh_eq]
        have hlt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
        have hgt : 1 < Real.exp 2 := Real.one_lt_exp_iff.2 (by norm_num)
        linarith
      exact sq_pos_of_ne_zero (by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_ne_zero hsinh_pos.ne' (Real.cosh_pos 2).ne')
    linarith
  exact ⟨2, γ, 1, μ, (GremNode 2 → ℝ), inferInstance, P, inferInstance, X, Φ,
    rfl, hγ_pos, hγ_sum, one_pos, hX_ind, hX_law, hΦ_cont, ⟨ν₁, ν₂, hΦ_ne⟩,
    boltzmannGibbsPrinciple hγ_pos hγ_sum one_pos μ hX_ind hX_law hΦ_cont⟩

end LowerBound

end Papers.arxiv_2401_13507
