module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Golovnev, Zeyu Guo, Pooya Hatami,
   Satyajeet Nagargoje, Chao Yan, "Hilbert Functions and Low-Degree Randomness Extractors",
   arXiv:2405.10277, https://arxiv.org/abs/2405.10277. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10277.Extractors
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multi-Output Low-Degree Extractors

Formalizes Section 8.2 (Theorem 8.4, `thm:extr-multi-output`) of Golovnev, Guo, Hatami, Nagargoje,
and Yan, *Hilbert Functions and Low-Degree Randomness Extractors* (`arXiv:2405.10277`), establishing
both repaired regimes:

* `prob_isDetExtractor_multiOutput_ge`: for all `n ≥ 2^100`, `d ≥ 6`, `k - 2t ≥ 5 log₂ n`, and
  `ε = (2d / (k - 2t)^{1/4})^d + ε' ≤ 1/4`, `t` independent random degree-`d` polynomials form a
  `t ε`-extractor for `𝒴` with probability at least
  `1 - |𝒳| · exp(3n + t + 1 - 30 (k - 2t)^{d/2} / n²)`.
* `prob_isDetExtractor_multiOutput_quarter_ge`: under the additional regime `t ≤ k / 4` (with
  `k - 2t ≥ 5 log₂ n`), the same probability bound holds with the paper's literal error parameter
  `ε = (2d / k^{1/4})^d + ε' ≤ 1/4`.
-/

public section

namespace Papers.arxiv_2405_10277

open Finset
open scoped Cslib.Probability.PMF

section MultiOutputHelpers

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← μ.tsum_coe]
  exact tsum_le_tsum (fun a => Set.indicator_le_self s μ a)

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (s : Set α) :
    μ.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ s)

private theorem pmf_toOuterMeasure_univ {α : Type*} (μ : PMF α) :
    μ.toOuterMeasure Set.univ = 1 := by
  rw [PMF.toOuterMeasure_apply]
  simp [μ.tsum_coe]

/-- Pointwise evaluation of a `t`-tuple of `F2Poly n d` polynomials. -/
private def evalPolyTuple {n d t : ℕ} (ps : Fin t → F2Poly n d) (x : Fin n → ZMod 2) :
    Fin t → ZMod 2 :=
  fun j => MvPolynomial.eval x (ps j).1

/-- Fiber of `evalPolyTuple ps` above a target bit vector `b : Fin t → ZMod 2`. -/
private def polyFiber {n d t : ℕ} (ps : Fin t → F2Poly n d) (b : Fin t → ZMod 2) :
    Set (Fin n → ZMod 2) :=
  {x | evalPolyTuple ps x = b}

/-- Recursive good-prefix event `E_i`: every conditioned source in `𝒳_{j}` (`j < i`) is
`δ`-extracted by `ps j`. -/
private def GoodMultiPrefix {n d : ℕ} (𝒳 : Finset (PMF (Fin n → ZMod 2))) (δ : ℝ) :
    ∀ i : ℕ, (Fin i → F2Poly n d) → Prop
  | 0, _ => True
  | i + 1, ps =>
    GoodMultiPrefix 𝒳 δ i (fun j => ps j.castSucc) ∧
    ∀ X ∈ 𝒳, ∀ b : Fin i → ZMod 2,
      ∀ h : ∃ x ∈ polyFiber (fun j => ps j.castSucc) b, x ∈ X.support,
        IsBitExtractorFor (fun x => MvPolynomial.eval x (ps (Fin.last i)).1)
          (X.filter (polyFiber (fun j => ps j.castSucc) b) h) δ

/-- `PMF.filter` applied to a set `s` equals dividing pointwise by `X.toOuterMeasure s`. -/
private theorem pmf_filter_toReal_eq {α : Type*} (X : PMF α) (s : Set α)
    (hs : ∃ a ∈ s, a ∈ X.support) (a : α) [Decidable (a ∈ s)] :
    (X.filter s hs a).toReal =
      if a ∈ s then (X a).toReal / (X.toOuterMeasure s).toReal else 0 := by
  rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ← div_eq_mul_inv]
  by_cases ha : a ∈ s
  · simp [ha]
  · simp [ha]

/-- Conditioning a distribution `X` on a single `δ`-extracted bit (`δ ≤ 1/4`) loses at most `2`
bits of min-entropy and keeps both fibers nonempty in `X.support`. -/
private theorem filter_single_bit_minEntropy {n : ℕ} {X : PMF (Fin n → ZMod 2)}
    {f : (Fin n → ZMod 2) → ZMod 2} {m : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (hm : 2 ≤ m) (hH : (m : ℝ) ≤ Cslib.Probability.PMF.minEntropy X)
    (hext : IsBitExtractorFor f X δ) (y : ZMod 2) :
    ∃ hne : ∃ x ∈ {x | f x = y}, x ∈ X.support,
      ((m - 2 : ℕ) : ℝ) ≤ Cslib.Probability.PMF.minEntropy (X.filter {x | f x = y} hne) := by
  classical
  have hmass_ge : 1 / 4 ≤ (X.toOuterMeasure {x | f x = y}).toReal := by
    rw [isBitExtractorFor_iff] at hext
    have h1 : ((X.map f) 1).toReal = (X.toOuterMeasure {x | f x = 1}).toReal := by
      congr 1; rw [PMF.map_apply, PMF.toOuterMeasure_apply]
      refine tsum_congr fun x => by simp [Set.indicator_apply, eq_comm]
    have h01 : (X.toOuterMeasure {x | f x = 0}).toReal +
        (X.toOuterMeasure {x | f x = 1}).toReal = 1 := by
      have htot : ∑ x : Fin n → ZMod 2, (X x).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← X.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun x _ => X.apply_ne_top x]
      have hsum : ∀ b : ZMod 2, (X.toOuterMeasure {x | f x = b}).toReal =
          ∑ x : Fin n → ZMod 2, if f x = b then (X x).toReal else 0 := by
        intro b
        rw [PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum fun _ _ => by
            simp only [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top]]
        refine Finset.sum_congr rfl fun x _ => by
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> simp
      rw [hsum 0, hsum 1, ← Finset.sum_add_distrib, ← htot]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h01_ne : (0 : ZMod 2) ≠ 1 := by decide
      have hfx : f x = 0 ∨ f x = 1 := by
        generalize f x = z
        fin_cases z
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hfx with h0 | h1
      · simp [h0, h01_ne]
      · simp [h1, h01_ne.symm]
    rw [h1, abs_le] at hext
    have hy : y = 0 ∨ y = 1 := by
      fin_cases y
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hy with rfl | rfl <;> linarith
  have hne : ∃ x ∈ {x | f x = y}, x ∈ X.support := by
    by_contra hall
    push Not at hall
    have hzero : X.toOuterMeasure {x | f x = y} = 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Finset.sum_eq_zero]
      intro x _
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hx
      · exact (PMF.apply_eq_zero_iff X x).mpr (hall x hx)
      · rfl
    rw [hzero, ENNReal.toReal_zero] at hmass_ge
    linarith
  refine ⟨hne, ?_⟩
  rw [Cslib.Probability.PMF.le_minEntropy_iff]
  intro x
  rw [pmf_filter_toReal_eq]
  split_ifs with hx
  · have hpt : (X x).toReal ≤ (2 : ℝ) ^ (-(m : ℝ)) :=
      (Cslib.Probability.PMF.le_minEntropy_iff X).mp hH x
    have hpow : (2 : ℝ) ^ (-(m : ℝ)) / (1 / 4 : ℝ) = (2 : ℝ) ^ (-((m - 2 : ℕ) : ℝ)) := by
      rw [Nat.cast_sub hm, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num,
        ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    calc (X x).toReal / (X.toOuterMeasure {x | f x = y}).toReal
        ≤ (2 : ℝ) ^ (-(m : ℝ)) / (1 / 4 : ℝ) := by
          exact div_le_div₀ (by positivity) hpt (by norm_num) hmass_ge
      _ = (2 : ℝ) ^ (-((m - 2 : ℕ) : ℝ)) := hpow
  · positivity

/-- Nested `PMF.filter` collapses to `PMF.filter` on the intersection. -/
private theorem pmf_filter_filter {α : Type*} (X : PMF α) (s t : Set α)
    (hs : ∃ a ∈ s, a ∈ X.support)
    (ht : ∃ a ∈ t, a ∈ (X.filter s hs).support)
    (hst : ∃ a ∈ s ∩ t, a ∈ X.support) :
    (X.filter s hs).filter t ht = X.filter (s ∩ t) hst := by
  classical
  have hs_ne0 : X.toOuterMeasure s ≠ 0 := by
    obtain ⟨a₀, ha₀s, ha₀sup⟩ := hs
    intro h0
    have hle : X a₀ ≤ X.toOuterMeasure s := by
      rw [PMF.toOuterMeasure_apply]
      calc X a₀ = s.indicator X a₀ := (Set.indicator_of_mem ha₀s _).symm
        _ ≤ ∑' x, s.indicator X x := le_tsum (s.indicator X) a₀
    rw [h0, nonpos_iff_eq_zero] at hle
    exact (PMF.mem_support_iff X a₀).mp ha₀sup hle
  have hs_ne_top : X.toOuterMeasure s ≠ ⊤ := pmf_toOuterMeasure_ne_top X s
  have hmeas_eq : (X.filter s hs).toOuterMeasure t =
      X.toOuterMeasure (s ∩ t) * (X.toOuterMeasure s)⁻¹ := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun x => ?_
    by_cases hxs : x ∈ s <;> by_cases hxt : x ∈ t
    · simp only [Set.indicator_of_mem hxt, Set.indicator_of_mem (Set.mem_inter hxs hxt),
        PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem hxs]
    · simp [hxs, hxt]
    · simp only [Set.indicator_of_mem hxt, Set.indicator_of_notMem (show x ∉ s ∩ t by simp [hxs]),
        PMF.filter_apply, Set.indicator_of_notMem hxs, zero_mul]
    · simp [hxs, hxt]
  ext a
  by_cases has : a ∈ s <;> by_cases hat : a ∈ t
  · rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem hat,
      PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem has,
      PMF.filter_apply, ← PMF.toOuterMeasure_apply, Set.indicator_of_mem (Set.mem_inter has hat),
      hmeas_eq]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hs_ne0))
      (Or.inr (ENNReal.inv_ne_zero.mpr hs_ne_top)), inv_inv]
    rw [mul_assoc, mul_left_comm (X.toOuterMeasure s)⁻¹,
      ENNReal.inv_mul_cancel hs_ne0 hs_ne_top, mul_one]
  · simp [PMF.filter_apply, has, hat]
  · simp [PMF.filter_apply, has, hat]
  · simp [PMF.filter_apply, has, hat]

/-- Inductively, `GoodMultiPrefix 𝒳 δ i ps` guarantees that every conditioned fiber `X | ps(X) = b`
is nonempty and has min-entropy at least `k - 2 * i`. -/
private theorem minEntropy_polyFiber_of_good {n d k : ℕ} {𝒳 : Finset (PMF (Fin n → ZMod 2))}
    {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (h𝒳 : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) :
    ∀ {i : ℕ}, 2 * i ≤ k → ∀ (ps : Fin i → F2Poly n d),
      GoodMultiPrefix 𝒳 δ i ps →
      ∀ X ∈ 𝒳, ∀ b : Fin i → ZMod 2,
        ∃ hne : ∃ x ∈ polyFiber ps b, x ∈ X.support,
          ((k - 2 * i : ℕ) : ℝ) ≤
            Cslib.Probability.PMF.minEntropy (X.filter (polyFiber ps b) hne)
  | 0, _, ps, _, X, hX, b => by
    have huniv : polyFiber ps b = Set.univ := by
      ext x
      exact ⟨fun _ => trivial, fun _ => funext fun j => j.elim0⟩
    obtain ⟨x₀, hx₀⟩ := X.support_nonempty
    have hne : ∃ x ∈ polyFiber ps b, x ∈ X.support := ⟨x₀, huniv ▸ Set.mem_univ x₀, hx₀⟩
    refine ⟨hne, ?_⟩
    have hfilt_eq : X.filter (polyFiber ps b) hne = X := by
      ext x
      rw [PMF.filter_apply, huniv, Set.indicator_univ, X.tsum_coe]
      simp
    simpa [hfilt_eq] using h𝒳 X hX
  | i + 1, hi, ps, hgood, X, hX, b => by
    obtain ⟨hprev, hstep⟩ := hgood
    let ps' : Fin i → F2Poly n d := fun j => ps j.castSucc
    let b' : Fin i → ZMod 2 := fun j => b j.castSucc
    obtain ⟨hne', hH'⟩ :=
      minEntropy_polyFiber_of_good hδ h𝒳 (by omega : 2 * i ≤ k) ps' hprev X hX b'
    have hext := hstep X hX b' hne'
    obtain ⟨hne_step, hH_step⟩ := filter_single_bit_minEntropy hδ (by omega : 2 ≤ k - 2 * i) hH'
      hext (b (Fin.last i))
    have hinter : polyFiber ps' b' ∩ {x | MvPolynomial.eval x (ps (Fin.last i)).1 =
      b (Fin.last i)} =
        polyFiber ps b := by
      ext x
      simp only [Set.mem_inter_iff, polyFiber, Set.mem_ofPred_eq, funext_iff, evalPolyTuple]
      constructor
      · rintro ⟨h1, h2⟩ j
        exact Fin.lastCases h2 h1 j
      · intro h
        exact ⟨fun j => h j.castSucc, h (Fin.last i)⟩
    have hne_all : ∃ x ∈ polyFiber ps b, x ∈ X.support := by
      obtain ⟨x, hx1, hx2⟩ := hne_step
      have hx_s := (PMF.mem_support_filter_iff hne').mp hx2
      exact ⟨x, hinter ▸ ⟨hx_s.1, hx1⟩, hx_s.2⟩
    refine ⟨hne_all, ?_⟩
    have hfilt_eq : (X.filter (polyFiber ps' b') hne').filter
        {x | MvPolynomial.eval x (ps (Fin.last i)).1 = b (Fin.last i)} hne_step =
        X.filter (polyFiber ps b) hne_all := by
      have hne_inter : ∃ x ∈ polyFiber ps' b' ∩
          {x | MvPolynomial.eval x (ps (Fin.last i)).1 = b (Fin.last i)}, x ∈ X.support :=
        hinter.symm ▸ hne_all
      have h1 := pmf_filter_filter X (polyFiber ps' b')
        {x | MvPolynomial.eval x (ps (Fin.last i)).1 = b (Fin.last i)} hne' hne_step hne_inter
      rw [h1]
      congr 1
    have hsub_eq : k - 2 * i - 2 = k - 2 * (i + 1) := by omega
    rw [← hfilt_eq, ← hsub_eq]
    exact hH_step

/-- Statistical distance between two `bind`s sharing the same mixing distribution `w` is at most
the `w`-weighted average of fiberwise statistical distances. -/
private theorem dist_bind_right_le_sum {α β : Type*} [Fintype α] [Fintype β]
    (w : PMF α) (f g : α → PMF β) :
    dist (w.bind f) (w.bind g) ≤ ∑ a : α, (w a).toReal * dist (f a) (g a) := by
  rw [Cslib.Probability.PMF.dist_eq]
  simp_rw [Cslib.Probability.PMF.dist_eq]
  have hterm : ∀ b : β,
      |((w.bind f) b).toReal - ((w.bind g) b).toReal| ≤
        ∑ a : α, (w a).toReal * |(f a b).toReal - (g a b).toReal| := by
    intro b
    have hf : ((w.bind f) b).toReal = ∑ a : α, (w a).toReal * (f a b).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (w.apply_ne_top a) ((f a).apply_ne_top b)]
      refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
    have hg : ((w.bind g) b).toReal = ∑ a : α, (w a).toReal * (g a b).toReal := by
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (w.apply_ne_top a) ((g a).apply_ne_top b)]
      refine Finset.sum_congr rfl fun a _ => ENNReal.toReal_mul
    rw [hf, hg, ← Finset.sum_sub_distrib]
    have hfac : ∑ a : α, ((w a).toReal * (f a b).toReal - (w a).toReal * (g a b).toReal) =
        ∑ a : α, (w a).toReal * ((f a b).toReal - (g a b).toReal) :=
      Finset.sum_congr rfl fun a _ => by ring
    rw [hfac]
    calc |∑ a : α, (w a).toReal * ((f a b).toReal - (g a b).toReal)|
        ≤ ∑ a : α, |(w a).toReal * ((f a b).toReal - (g a b).toReal)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ a : α, (w a).toReal * |(f a b).toReal - (g a b).toReal| :=
          Finset.sum_congr rfl fun a _ => by rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  calc (∑ b : β, |((w.bind f) b).toReal - ((w.bind g) b).toReal|) / 2
      ≤ (∑ b : β, ∑ a : α, (w a).toReal * |(f a b).toReal - (g a b).toReal|) / 2 :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun b _ => hterm b) (by norm_num)
    _ = (∑ a : α, ∑ b : β, (w a).toReal * |(f a b).toReal - (g a b).toReal|) / 2 := by
        rw [Finset.sum_comm]
    _ = ∑ a : α, (w a).toReal * ((∑ b : β, |(f a b).toReal - (g a b).toReal|) / 2) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, mul_div_assoc]

/-- Hybrid argument: if `GoodMultiPrefix 𝒳 δ t ps` holds, then for every `X ∈ 𝒳`, the `t`-bit
output `evalPolyTuple ps (X)` is `(t * δ)`-close to `U_t`. -/
private theorem dist_evalPolyTuple_le_of_good {n d k : ℕ} {𝒳 : Finset (PMF (Fin n → ZMod 2))}
    {δ : ℝ} (hδ : δ ≤ 1 / 4)
    (h𝒳 : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X) :
    ∀ {i : ℕ}, 2 * i ≤ k → ∀ (ps : Fin i → F2Poly n d),
      GoodMultiPrefix 𝒳 δ i ps →
      ∀ X ∈ 𝒳,
        dist (X.map (evalPolyTuple ps)) (Cslib.Probability.PMF.uniformOfFintype (Fin i → ZMod 2)) ≤
          (i : ℝ) * δ
  | 0, _, ps, _, X, _ => by
    have heq : X.map (evalPolyTuple ps) = Cslib.Probability.PMF.uniformOfFintype (Fin 0 →
      ZMod 2) := by
      ext b
      have hb : b = Fin.elim0 := funext fun j => j.elim0
      subst hb
      have h1 : (X.map (evalPolyTuple ps)) Fin.elim0 = 1 := by
        rw [PMF.map_apply]
        trans ∑' x, X x
        · refine tsum_congr fun x => by
            simp [show Fin.elim0 = evalPolyTuple ps x from funext fun j => j.elim0]
        · exact X.tsum_coe
      rw [h1, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp
    rw [heq, dist_self]; simp
  | i + 1, hi, ps, hgood, X, hX => by
    classical
    obtain ⟨hprev, hstep⟩ := hgood
    let ps' : Fin i → F2Poly n d := fun j => ps j.castSucc
    let q : F2Poly n d := ps (Fin.last i)
    have hIH := dist_evalPolyTuple_le_of_good hδ h𝒳 (by omega : 2 * i ≤ k) ps' hprev X hX
    have hfib_ne : ∀ b : Fin i → ZMod 2, ∃ x ∈ polyFiber ps' b, x ∈ X.support := fun b =>
      (minEntropy_polyFiber_of_good hδ h𝒳 (by omega : 2 * i ≤ k) ps' hprev X hX b).1
    let W := X.map (evalPolyTuple ps')
    let K_real (b : Fin i → ZMod 2) : PMF (Fin (i + 1) → ZMod 2) :=
      ((X.filter (polyFiber ps' b) (hfib_ne b)).map fun x => MvPolynomial.eval x q.1).map
        (fun y => Fin.snoc b y)
    let K_unif (b : Fin i → ZMod 2) : PMF (Fin (i + 1) → ZMod 2) :=
      (Cslib.Probability.PMF.uniformOfFintype (ZMod 2)).map (fun y => Fin.snoc b y)
    -- Law of total probability: `X.map (evalPolyTuple ps) = W.bind K_real`.
    have hreal_eq : X.map (evalPolyTuple ps) = W.bind K_real := by
      ext v
      set b : Fin i → ZMod 2 := fun j => v j.castSucc
      set y : ZMod 2 := v (Fin.last i)
      have hv_eq : v = Fin.snoc b y := by
        ext j; refine Fin.lastCases (by simp [y]) (fun k => by simp [b]) j
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single b]
      · have hWb : W b = X.toOuterMeasure (polyFiber ps' b) := by
          rw [PMF.map_apply, PMF.toOuterMeasure_apply]
          refine tsum_congr fun x => by simp [Set.indicator_apply, polyFiber, eq_comm]
        have hWb_ne0 : W b ≠ 0 := by
          obtain ⟨x₀, hx₀1, hx₀2⟩ := hfib_ne b
          intro h0
          have hle : X x₀ ≤ W b := by
            rw [hWb, PMF.toOuterMeasure_apply]
            calc X x₀ = (polyFiber ps' b).indicator X x₀ := (Set.indicator_of_mem hx₀1 _).symm
              _ ≤ ∑' x, (polyFiber ps' b).indicator X x :=
                le_tsum ((polyFiber ps' b).indicator X) x₀
          rw [h0, nonpos_iff_eq_zero] at hle
          exact (PMF.mem_support_iff X x₀).mp hx₀2 hle
        have hKb : K_real b v =
            ((X.filter (polyFiber ps' b) (hfib_ne b)).map fun x => MvPolynomial.eval x q.1) y := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
          · simp [hv_eq]
          · intro y' _ hy'
            have hne : v ≠ Fin.snoc b y' := fun h => by
              have := congrFun h (Fin.last i)
              simp only [Fin.snoc_last] at this
              exact hy' this.symm
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hKb]
        conv_lhs => rw [PMF.map_apply]
        conv_rhs => arg 2; rw [PMF.map_apply]
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun x => ?_
        by_cases hx1 : x ∈ polyFiber ps' b <;> by_cases hx2 : y = MvPolynomial.eval x q.1
        · have hveq : v = evalPolyTuple ps x := by
            ext j; refine Fin.lastCases (by simpa [evalPolyTuple, q] using hx2)
              (fun m => by simpa [evalPolyTuple, b, ps'] using (congrFun hx1 m).symm) j
          simp only [hx2, hveq, ↓reduceIte, PMF.filter_apply, ← PMF.toOuterMeasure_apply, ← hWb,
            Set.indicator_of_mem hx1]
          rw [mul_left_comm, ENNReal.mul_inv_cancel hWb_ne0 (W.apply_ne_top b), mul_one]
        · have hvne : v ≠ evalPolyTuple ps x := fun h =>
            hx2 (by simpa [evalPolyTuple, y, q] using congrFun h (Fin.last i))
          simp [hx2, hvne]
        · have hvne : v ≠ evalPolyTuple ps x := fun h =>
            hx1 (funext fun m => by simpa [evalPolyTuple, b,
              ps'] using (congrFun h m.castSucc).symm)
          simp [PMF.filter_apply, hx1, hx2, hvne]
        · have hvne : v ≠ evalPolyTuple ps x := fun h =>
            hx1 (funext fun m => by simpa [evalPolyTuple, b,
              ps'] using (congrFun h m.castSucc).symm)
          simp [hx2, hvne]
      · intro b' _ hb'
        have h0 : K_real b' v = 0 := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
          intro y' _
          have hne : v ≠ Fin.snoc b' y' := fun h => hb' (funext fun m => by
            simpa [b] using (congrFun h m.castSucc).symm)
          simp [hne]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ b) h
    -- Product uniform identity: `U_{i + 1} = U_i.bind K_unif`.
    have hunif_eq : Cslib.Probability.PMF.uniformOfFintype (Fin (i + 1) → ZMod 2) =
        (Cslib.Probability.PMF.uniformOfFintype (Fin i → ZMod 2)).bind K_unif := by
      ext v
      set b : Fin i → ZMod 2 := fun j => v j.castSucc
      set y : ZMod 2 := v (Fin.last i)
      have hv_eq : v = Fin.snoc b y := by
        ext j; refine Fin.lastCases (by simp [y]) (fun k => by simp [b]) j
      rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single b]
      · have hKb : K_unif b v = Cslib.Probability.PMF.uniformOfFintype (ZMod 2) y := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
          · simp [hv_eq]
          · intro y' _ hy'
            have hne : v ≠ Fin.snoc b y' := fun h => hy' (by
              simpa [y] using (congrFun h (Fin.last i)).symm)
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ y) h
        rw [hKb, Cslib.Probability.PMF.uniformOfFintype_apply,
          Cslib.Probability.PMF.uniformOfFintype_apply,
          Cslib.Probability.PMF.uniformOfFintype_apply]
        simp only [Fintype.card_pi_const, ZMod.card, pow_succ, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [ENNReal.mul_inv (Or.inr (by norm_num)) (Or.inr (by simp))]
      · intro b' _ hb'
        have h0 : K_unif b' v = 0 := by
          rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_zero]
          intro y' _
          have hne : v ≠ Fin.snoc b' y' := fun h => hb' (funext fun m => by
            simpa [b] using (congrFun h m.castSucc).symm)
          simp [hne]
        simp [h0]
      · intro h; exact absurd (Finset.mem_univ b) h
    -- Triangle inequality through `W.bind K_unif`.
    have hstep1 : dist (W.bind K_real) (W.bind K_unif) ≤ δ := by
      have hle := dist_bind_right_le_sum W K_real K_unif
      have hsum_le : ∑ b : Fin i → ZMod 2, (W b).toReal * dist (K_real b) (K_unif b) ≤
          ∑ b : Fin i → ZMod 2, (W b).toReal * δ := by
        refine Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hmap := Cslib.Probability.PMF.dist_map_le
          ((X.filter (polyFiber ps' b) (hfib_ne b)).map fun x => MvPolynomial.eval x q.1)
          (Cslib.Probability.PMF.uniformOfFintype (ZMod 2))
          (fun y : ZMod 2 => (Fin.snoc b y : Fin (i + 1) → ZMod 2))
        have hbit :
            dist ((X.filter (polyFiber ps' b) (hfib_ne b)).map fun x => MvPolynomial.eval x q.1)
              (Cslib.Probability.PMF.uniformOfFintype (ZMod 2)) ≤ δ := by
          have := hstep X hX b (hfib_ne b)
          rwa [isBitExtractorFor_iff, ← dist_uniformOfFintype_zmod2] at this
        exact hmap.trans hbit
      have hW1 : ∑ b : Fin i → ZMod 2, (W b).toReal = 1 := by
        rw [← ENNReal.toReal_one, ← W.tsum_coe, tsum_fintype,
          ENNReal.toReal_sum fun b _ => W.apply_ne_top b]
      rw [← Finset.sum_mul, hW1, one_mul] at hsum_le
      exact hle.trans hsum_le
    have hstep2 : dist (W.bind K_unif)
        ((Cslib.Probability.PMF.uniformOfFintype (Fin i → ZMod 2)).bind K_unif) ≤ (i : ℝ) * δ :=
      (dist_bind_left_le_dist W _ K_unif).trans hIH
    rw [hreal_eq, hunif_eq]
    have htri := dist_triangle (W.bind K_real) (W.bind K_unif)
      ((Cslib.Probability.PMF.uniformOfFintype (Fin i → ZMod 2)).bind K_unif)
    push_cast
    linarith

/-- Core probability bound for `GoodMultiPrefix 𝒳 δ t` parameterized by `k_base`. -/
private theorem prob_isDetExtractor_multiOutput_core {n d k t : ℕ} {k_base ε' : ℝ}
    (hn : 2 ^ 100 ≤ n) (hd : 6 ≤ d)
    (hk_log : 5 * Real.logb 2 n ≤ ((k - 2 * t : ℕ) : ℝ))
    (hkb_lo : ((k - 2 * t : ℕ) : ℝ) ≤ k_base)
    (hkb_hi : k_base ≤ 2 * ((k - 2 * t : ℕ) : ℝ))
    (𝒳 : Finset (PMF (Fin n → ZMod 2)))
    (h𝒳 : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X)
    (𝒴 : Set (PMF (Fin n → ZMod 2)))
    (h𝒴 : ∀ Y ∈ 𝒴, IsCloseToConvexComb (𝒳 : Set _) ε' Y)
    (hε_le : (2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d + ε' ≤ 1 / 4) :
    let ε : ℝ := (2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d + ε'
    1 - (𝒳.card : ℝ) *
        Real.exp (3 * n + t + 1 - 30 * ((k - 2 * t : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) ≤
      ((Cslib.Probability.PMF.uniformOfFintype (Fin t → F2Poly n d)).toOuterMeasure
        {ps : Fin t → F2Poly n d |
          IsDetExtractor (evalPolyTuple ps) 𝒴 k ((t : ℝ) * ε)}).toReal := by
  classical
  intro ε
  rcases Set.eq_empty_or_nonempty 𝒴 with rfl | ⟨Y₀, hY₀⟩
  · have hall : {ps : Fin t → F2Poly n d |
        IsDetExtractor (evalPolyTuple ps) ∅ k ((t : ℝ) * ε)} = Set.univ := by
      ext ps; simp [isDetExtractor_iff]
    rw [hall, pmf_toOuterMeasure_univ, ENNReal.toReal_one]
    have : 0 ≤ (𝒳.card : ℝ) *
        Real.exp (3 * n + t + 1 - 30 * ((k - 2 * t : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
      positivity
    linarith
  have hε'_nn : 0 ≤ ε' := by
    obtain ⟨Z, _, hdist⟩ := isCloseToConvexComb_iff.mp (h𝒴 Y₀ hY₀)
    exact dist_nonneg.trans hdist
  set δ : ℝ := (2 * (d : ℝ) / k_base ^ ((1 : ℝ) / 4)) ^ d
  have hδ_le : δ ≤ 1 / 4 := by linarith
  have hlog100 : (100 : ℝ) ≤ Real.logb 2 n := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h2 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h1
    simpa [Real.logb_pow] using h2
  have hkm2t_ge500 : 500 ≤ k - 2 * t := by
    have : (500 : ℝ) ≤ ((k - 2 * t : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have h2t_le_k : 2 * t ≤ k := by omega
  have hkb_pos : 0 < k_base := by
    have : (500 : ℝ) ≤ ((k - 2 * t : ℕ) : ℝ) := by exact_mod_cast hkm2t_ge500
    linarith
  have hδ_pos : 0 < δ := by positivity
  set E_exp : ℝ := Real.exp (3 * n - 30 * ((k - 2 * t : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2)
  -- Inductive bound on `Pr[¬ GoodMultiPrefix 𝒳 δ i ps]` for all `i ≤ t`.
  have hfail_ind : ∀ i : ℕ, i ≤ t →
      ((Cslib.Probability.PMF.uniformOfFintype (Fin i → F2Poly n d)).toOuterMeasure
        {ps | ¬ GoodMultiPrefix 𝒳 δ i ps}).toReal ≤
        ((2 : ℝ) ^ i - 1) * (𝒳.card : ℝ) * E_exp := by
    intro i
    induction i with
    | zero =>
      intro _
      have hemp : {ps : Fin 0 → F2Poly n d | ¬ GoodMultiPrefix 𝒳 δ 0 ps} = ∅ := by
        ext ps; simp [GoodMultiPrefix]
      rw [hemp]
      simp
    | succ i ih =>
      intro hi_le
      let μ_next := Cslib.Probability.PMF.uniformOfFintype (Fin (i + 1) → F2Poly n d)
      let μ_prev := Cslib.Probability.PMF.uniformOfFintype (Fin i → F2Poly n d)
      let μ_one := Cslib.Probability.PMF.uniformOfFintype (F2Poly n d)
      let BadPrev : Finset (Fin (i + 1) → F2Poly n d) :=
        Finset.univ.filter fun ps => ¬ GoodMultiPrefix 𝒳 δ i (fun j => ps j.castSucc)
      let BadStep : Finset (Fin (i + 1) → F2Poly n d) :=
        Finset.univ.filter fun ps =>
          GoodMultiPrefix 𝒳 δ i (fun j => ps j.castSucc) ∧ ¬ GoodMultiPrefix 𝒳 δ (i + 1) ps
      have hsub : (Finset.univ.filter fun ps : Fin (i + 1) → F2Poly n d =>
          ps ∈ {ps | ¬ GoodMultiPrefix 𝒳 δ (i + 1) ps}) ⊆ BadPrev ∪ BadStep := by
        intro ps hps
        have hnot : ¬ GoodMultiPrefix 𝒳 δ (i + 1) ps := (Finset.mem_filter.mp hps).2
        by_cases hp : GoodMultiPrefix 𝒳 δ i (fun j => ps j.castSucc)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hnot⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      -- Split product space `(Fin (i + 1) → F2Poly n d) ≃ (Fin i → F2Poly n d) × F2Poly n d`.
      let eSplit : (Fin (i + 1) → F2Poly n d) ≃ (Fin i → F2Poly n d) × F2Poly n d :=
        { toFun := fun ps => (fun j => ps j.castSucc, ps (Fin.last i))
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun ps => funext fun j => Fin.lastCases (by simp) (fun k => by simp) j
          right_inv := fun p => Prod.ext (funext fun j => by simp) (by simp) }
      have hcard_split : Fintype.card (Fin (i + 1) → F2Poly n d) =
          Fintype.card (Fin i → F2Poly n d) * Fintype.card (F2Poly n d) := by
        rw [Fintype.card_congr eSplit, Fintype.card_prod]
      have hBadPrev_card : BadPrev.card =
          (Finset.univ.filter fun ps' : Fin i → F2Poly n d => ¬ GoodMultiPrefix 𝒳 δ i ps').card *
            Fintype.card (F2Poly n d) := by
        have hbij : BadPrev.card =
            ((Finset.univ.filter fun ps' : Fin i → F2Poly n d =>
                ¬ GoodMultiPrefix 𝒳 δ i ps') ×ˢ (Finset.univ : Finset (F2Poly n d))).card := by
          refine Finset.card_bij (fun ps _ => eSplit ps) ?_ ?_ ?_
          · intro ps hps
            exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp hps).2⟩, Finset.mem_univ _⟩
          · intro _ _ _ _ h; exact eSplit.injective h
          · rintro ⟨ps', q⟩ hp
            have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
            refine ⟨eSplit.symm (ps', q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              eSplit.apply_symm_apply _⟩
            simpa [eSplit] using h1
        rw [hbij, Finset.card_product, Finset.card_univ]
      have hBadPrev_prob : (BadPrev.card : ℝ) / (Fintype.card (Fin (i + 1) → F2Poly n d) : ℝ) ≤
          ((2 : ℝ) ^ i - 1) * (𝒳.card : ℝ) * E_exp := by
        have hIH := ih (Nat.le_of_succ_le hi_le)
        rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hIH
        rw [hBadPrev_card, hcard_split]
        push_cast
        have hpos : (0 : ℝ) < Fintype.card (F2Poly n d) := Nat.cast_pos.mpr Fintype.card_pos
        rw [mul_div_mul_right _ _ hpos.ne']
        exact hIH
      have hBadStep_prob : (BadStep.card : ℝ) / (Fintype.card (Fin (i + 1) → F2Poly n d) : ℝ) ≤
          (2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp := by
        -- Fiber over `ps' : Fin i → F2Poly n d`.
        have hmaps : ∀ ps ∈ BadStep, (fun j => ps j.castSucc) ∈
            (Finset.univ.filter fun ps' : Fin i → F2Poly n d => GoodMultiPrefix 𝒳 δ i ps') := by
          intro ps hps
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hps).2.1⟩
        rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum, Finset.sum_div]
        have hfiber : ∀ ps' ∈ (Finset.univ.filter fun ps' : Fin i → F2Poly n d =>
              GoodMultiPrefix 𝒳 δ i ps'),
            ((BadStep.filter fun ps => (fun j => ps j.castSucc) = ps').card : ℝ) /
              (Fintype.card (F2Poly n d) : ℝ) ≤ (2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp := by
          intro ps' hps'
          have hgood' : GoodMultiPrefix 𝒳 δ i ps' := (Finset.mem_filter.mp hps').2
          have hfib_ne : ∀ X ∈ 𝒳, ∀ b : Fin i → ZMod 2,
              ∃ x ∈ polyFiber ps' b, x ∈ X.support := fun X hX b =>
            (minEntropy_polyFiber_of_good hδ_le h𝒳 (by omega : 2 * i ≤ k) ps' hgood' X hX b).1
          let BadQ (X : PMF (Fin n → ZMod 2)) (b : Fin i → ZMod 2) : Finset (F2Poly n d) :=
            if hX : X ∈ 𝒳 then
              Finset.univ.filter fun q =>
                ¬ IsBitExtractorFor (fun x => MvPolynomial.eval x q.1)
                  (X.filter (polyFiber ps' b) (hfib_ne X hX b)) δ
            else ∅
          have hfib_le : (BadStep.filter fun ps => (fun j => ps j.castSucc) = ps').card ≤
              (𝒳.biUnion fun X => (Finset.univ : Finset (Fin i → ZMod 2)).biUnion fun b =>
                BadQ X b).card := by
            refine Finset.card_le_card_of_injOn (fun ps => ps (Fin.last i)) ?_ ?_
            · intro ps hps
              have h1 := Finset.mem_filter.mp hps
              have h2 := (Finset.mem_filter.mp h1.1).2
              have hnot : ¬ ∀ X ∈ 𝒳, ∀ b : Fin i → ZMod 2,
                  ∀ h : ∃ x ∈ polyFiber ps' b, x ∈ X.support,
                    IsBitExtractorFor (fun x => MvPolynomial.eval x (ps (Fin.last i)).1)
                      (X.filter (polyFiber ps' b) h) δ := by
                intro hall
                apply h2.2
                exact ⟨h2.1, fun X hX b h => by
                  have := hall X hX b (h1.2 ▸ h)
                  simpa [h1.2] using this⟩
              push Not at hnot
              obtain ⟨X, hX, b, hne_b, hbad⟩ := hnot
              refine Finset.mem_biUnion.mpr ⟨X, hX, Finset.mem_biUnion.mpr
                ⟨b, Finset.mem_univ b, ?_⟩⟩
              simp only [BadQ, hX, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hbad
            · intro ps₁ hps₁ ps₂ hps₂ hlast
              have h1 := (Finset.mem_filter.mp hps₁).2
              have h2 := (Finset.mem_filter.mp hps₂).2
              funext j
              exact Fin.lastCases hlast (fun m => (congrFun h1 m).trans (congrFun h2 m).symm) j
          have hEach : ∀ X ∈ 𝒳, ∀ b : Fin i → ZMod 2,
              ((BadQ X b).card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) ≤ E_exp := by
            intro X hX b
            have hH_b : ((k - 2 * t : ℕ) : ℝ) ≤
                Cslib.Probability.PMF.minEntropy (X.filter (polyFiber ps' b) (hfib_ne X hX b)) := by
              have h1 := (minEntropy_polyFiber_of_good hδ_le h𝒳 (by omega : 2 * i ≤ k)
                ps' hgood' X hX b).2
              have hle : ((k - 2 * t : ℕ) : ℝ) ≤ ((k - 2 * i : ℕ) : ℝ) := by
                exact_mod_cast (show k - 2 * t ≤ k - 2 * i by omega)
              exact hle.trans h1
            have hmain := prob_isBitExtractorFor_ge (d := d) (by omega : 1 ≤ n)
              (by omega : 1 ≤ k - 2 * t) hδ_pos (X.filter (polyFiber ps' b) (hfib_ne X hX b)) hH_b
            have hexp := extr_exponent_ge hn hd hk_log hkb_lo hkb_hi hδ_pos (by linarith) le_rfl
            dsimp only at hmain hexp
            rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal] at hmain
            simp only [Set.mem_ofPred_eq] at hmain
            have hcompl := Finset.card_filter_add_card_filter_not
              (s := (Finset.univ : Finset (F2Poly n d)))
              (p := fun q : F2Poly n d => IsBitExtractorFor (fun x => MvPolynomial.eval x q.1)
                (X.filter (polyFiber ps' b) (hfib_ne X hX b)) δ)
            have hcard_pos : (0 : ℝ) < Fintype.card (F2Poly n d) :=
              Nat.cast_pos.mpr Fintype.card_pos
            have hcast : ((Finset.univ.filter fun q : F2Poly n d =>
                  IsBitExtractorFor (fun x => MvPolynomial.eval x q.1)
                    (X.filter (polyFiber ps' b) (hfib_ne X hX b)) δ).card : ℝ) +
                ((BadQ X b).card : ℝ) = (Fintype.card (F2Poly n d) : ℝ) := by
              simp only [BadQ, hX, ↓reduceDIte]
              exact_mod_cast hcompl
            have hratio_sum : ((Finset.univ.filter fun q : F2Poly n d =>
                  IsBitExtractorFor (fun x => MvPolynomial.eval x q.1)
                    (X.filter (polyFiber ps' b) (hfib_ne X hX b)) δ).card : ℝ) /
                  (Fintype.card (F2Poly n d) : ℝ) +
                ((BadQ X b).card : ℝ) / (Fintype.card (F2Poly n d) : ℝ) = 1 := by
              rw [← add_div, hcast, div_self hcard_pos.ne']
            have hexp_mon : Real.exp (3 * n - δ ^ 2 * (chooseLe
                  (Nat.floor (((k - 2 * t : ℕ) : ℝ) / 2 - Real.logb 2 (32 * n / δ))) d : ℝ) /
                  (7 * (32 : ℝ) ^ 2 * (n : ℝ) ^ 2)) ≤ E_exp :=
              Real.exp_le_exp.mpr (by linarith)
            linarith
          have hcard_sum : ((BadStep.filter fun ps => (fun j => ps j.castSucc) = ps').card : ℝ) ≤
              ∑ X ∈ 𝒳, ∑ b : Fin i → ZMod 2, ((BadQ X b).card : ℝ) := by
            have h1 : (𝒳.biUnion fun X => (Finset.univ : Finset (Fin i → ZMod 2)).biUnion
                fun b => BadQ X b).card ≤
                ∑ X ∈ 𝒳, ∑ b : Fin i → ZMod 2, (BadQ X b).card :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun X _ => Finset.card_biUnion_le)
            exact_mod_cast hfib_le.trans h1
          have hcard_pos : (0 : ℝ) < Fintype.card (F2Poly n d) := Nat.cast_pos.mpr Fintype.card_pos
          calc ((BadStep.filter fun ps => (fun j => ps j.castSucc) = ps').card : ℝ) /
                (Fintype.card (F2Poly n d) : ℝ)
              ≤ (∑ X ∈ 𝒳, ∑ b : Fin i → ZMod 2, ((BadQ X b).card : ℝ)) /
                  (Fintype.card (F2Poly n d) : ℝ) := by gcongr
            _ = ∑ X ∈ 𝒳, ∑ b : Fin i → ZMod 2, ((BadQ X b).card : ℝ) /
                  (Fintype.card (F2Poly n d) : ℝ) := by
                simp_rw [Finset.sum_div]
            _ ≤ ∑ _X ∈ 𝒳, ∑ _b : Fin i → ZMod 2, E_exp :=
                Finset.sum_le_sum fun X hX => Finset.sum_le_sum fun b _ => hEach X hX b
            _ = (2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp := by
                simp [ZMod.card]; ring
        have hprev_pos : (0 : ℝ) < Fintype.card (Fin i → F2Poly n d) :=
          Nat.cast_pos.mpr Fintype.card_pos
        have hgood_le_all : ((Finset.univ.filter fun ps' : Fin i → F2Poly n d =>
              GoodMultiPrefix 𝒳 δ i ps').card : ℝ) ≤ Fintype.card (Fin i → F2Poly n d) := by
          exact_mod_cast Finset.card_le_univ _
        calc ∑ ps' ∈ Finset.univ.filter (fun ps' : Fin i → F2Poly n d =>
                GoodMultiPrefix 𝒳 δ i ps'),
              ((BadStep.filter fun ps => (fun j => ps j.castSucc) = ps').card : ℝ) /
                (Fintype.card (Fin (i + 1) → F2Poly n d) : ℝ)
            = ∑ ps' ∈ Finset.univ.filter (fun ps' : Fin i → F2Poly n d =>
                GoodMultiPrefix 𝒳 δ i ps'),
                (((BadStep.filter fun ps => (fun j => ps j.castSucc) = ps').card : ℝ) /
                  (Fintype.card (F2Poly n d) : ℝ)) /
                  (Fintype.card (Fin i → F2Poly n d) : ℝ) := by
              refine Finset.sum_congr rfl fun ps' _ => ?_
              rw [hcard_split, Nat.cast_mul, div_div, mul_comm]
          _ ≤ ∑ _ps' ∈ Finset.univ.filter (fun ps' : Fin i → F2Poly n d =>
                GoodMultiPrefix 𝒳 δ i ps'),
                ((2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp) /
                  (Fintype.card (Fin i → F2Poly n d) : ℝ) :=
              Finset.sum_le_sum fun ps' hps' => div_le_div_of_nonneg_right (hfiber ps' hps')
                hprev_pos.le
          _ = (((Finset.univ.filter fun ps' : Fin i → F2Poly n d =>
                GoodMultiPrefix 𝒳 δ i ps').card : ℝ) / (Fintype.card (Fin i → F2Poly n d) : ℝ)) *
                ((2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 * ((2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp) :=
              mul_le_mul_of_nonneg_right ((div_le_one hprev_pos).mpr hgood_le_all) (by positivity)
          _ = (2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp := one_mul _
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
      have hcard_le : ((Finset.univ.filter fun ps : Fin (i + 1) → F2Poly n d =>
            ps ∈ {ps | ¬ GoodMultiPrefix 𝒳 δ (i + 1) ps}).card : ℝ) ≤
          (BadPrev.card : ℝ) + (BadStep.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hpos_all : (0 : ℝ) < Fintype.card (Fin (i + 1) → F2Poly n d) :=
        Nat.cast_pos.mpr Fintype.card_pos
      calc ((Finset.univ.filter fun ps : Fin (i + 1) → F2Poly n d =>
              ps ∈ {ps | ¬ GoodMultiPrefix 𝒳 δ (i + 1) ps}).card : ℝ) /
            (Fintype.card (Fin (i + 1) → F2Poly n d) : ℝ)
          ≤ ((BadPrev.card : ℝ) + (BadStep.card : ℝ)) /
              (Fintype.card (Fin (i + 1) → F2Poly n d) : ℝ) := by gcongr
        _ = (BadPrev.card : ℝ) / (Fintype.card (Fin (i + 1) → F2Poly n d) : ℝ) +
            (BadStep.card : ℝ) / (Fintype.card (Fin (i + 1) → F2Poly n d) : ℝ) := add_div _ _ _
        _ ≤ ((2 : ℝ) ^ i - 1) * (𝒳.card : ℝ) * E_exp + (2 : ℝ) ^ i * (𝒳.card : ℝ) * E_exp :=
            add_le_add hBadPrev_prob hBadStep_prob
        _ = ((2 : ℝ) ^ (i + 1) - 1) * (𝒳.card : ℝ) * E_exp := by rw [pow_succ]; ring
  -- Now relate `GoodMultiPrefix 𝒳 δ t` to `IsDetExtractor (evalPolyTuple ps) 𝒴 k (t * ε)`.
  let μ := Cslib.Probability.PMF.uniformOfFintype (Fin t → F2Poly n d)
  have hgood_sub : {ps : Fin t → F2Poly n d | GoodMultiPrefix 𝒳 δ t ps} ⊆
      {ps : Fin t → F2Poly n d | IsDetExtractor (evalPolyTuple ps) 𝒴 k ((t : ℝ) * ε)} := by
    intro ps hps
    rw [Set.mem_ofPred_eq, isDetExtractor_iff]
    intro Y hY _
    rw [isDetExtractorFor_iff]
    rcases Nat.eq_zero_or_pos t with rfl | ht_pos
    · have heq : Y.map (evalPolyTuple ps) = Cslib.Probability.PMF.uniformOfFintype (Fin 0 →
      ZMod 2) := by
        ext b
        have hb : b = Fin.elim0 := funext fun j => j.elim0
        subst hb
        have h1 : (Y.map (evalPolyTuple ps)) Fin.elim0 = 1 := by
          rw [PMF.map_apply]
          trans ∑' x, Y x
          · refine tsum_congr fun x => by
              simp [show Fin.elim0 = evalPolyTuple ps x from funext fun j => j.elim0]
          · exact Y.tsum_coe
        rw [h1, Cslib.Probability.PMF.uniformOfFintype_apply]; simp
      rw [heq, dist_self]; simp
    · have h1 := dist_map_le_of_isCloseToConvexComb (h𝒴 Y hY)
        (fun X hX => dist_evalPolyTuple_le_of_good hδ_le h𝒳 h2t_le_k ps hps X
          (Finset.mem_coe.mp hX))
      have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht_pos
      dsimp only [ε]
      nlinarith
  have hprob_mono : (μ.toOuterMeasure {ps | GoodMultiPrefix 𝒳 δ t ps}).toReal ≤
      (μ.toOuterMeasure {ps | IsDetExtractor (evalPolyTuple ps) 𝒴 k ((t : ℝ) * ε)}).toReal :=
    ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ _) (μ.toOuterMeasure.mono hgood_sub)
  have hadd1 : (μ.toOuterMeasure {ps | GoodMultiPrefix 𝒳 δ t ps}).toReal +
      (μ.toOuterMeasure {ps | ¬ GoodMultiPrefix 𝒳 δ t ps}).toReal = 1 := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    have hcompl := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin t → F2Poly n d)))
      (p := fun ps : Fin t → F2Poly n d => GoodMultiPrefix 𝒳 δ t ps)
    have hpos : (0 : ℝ) < Fintype.card (Fin t → F2Poly n d) := Nat.cast_pos.mpr Fintype.card_pos
    have hcast : ((Finset.univ.filter fun ps : Fin t → F2Poly n d =>
          GoodMultiPrefix 𝒳 δ t ps).card : ℝ) +
        ((Finset.univ.filter fun ps : Fin t → F2Poly n d =>
          ¬ GoodMultiPrefix 𝒳 δ t ps).card : ℝ) =
        (Fintype.card (Fin t → F2Poly n d) : ℝ) := by exact_mod_cast hcompl
    change ((Finset.univ.filter fun ps : Fin t → F2Poly n d =>
          GoodMultiPrefix 𝒳 δ t ps).card : ℝ) / (Fintype.card (Fin t → F2Poly n d) : ℝ) +
        ((Finset.univ.filter fun ps : Fin t → F2Poly n d =>
          ¬ GoodMultiPrefix 𝒳 δ t ps).card : ℝ) / (Fintype.card (Fin t → F2Poly n d) : ℝ) = 1
    rw [← add_div, hcast, div_self hpos.ne']
  have h2t_le_exp : (2 : ℝ) ^ t - 1 ≤ Real.exp ((t : ℝ) + 1) := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have h1 : (2 : ℝ) ^ t ≤ Real.exp (t : ℝ) := by
      calc (2 : ℝ) ^ t ≤ (Real.exp 1) ^ t := pow_le_pow_left₀ (by norm_num) h2e t
        _ = Real.exp (t : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have h2 : Real.exp (t : ℝ) ≤ Real.exp ((t : ℝ) + 1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hfail_t := hfail_ind t le_rfl
  have hexp_combine : Real.exp ((t : ℝ) + 1) * E_exp =
      Real.exp (3 * n + t + 1 - 30 * ((k - 2 * t : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
    dsimp only [E_exp]
    rw [← Real.exp_add]
    congr 1; ring
  have hbound : ((2 : ℝ) ^ t - 1) * (𝒳.card : ℝ) * E_exp ≤
      (𝒳.card : ℝ) * Real.exp (3 * n + t + 1 -
        30 * ((k - 2 * t : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) := by
    rw [← hexp_combine]
    have h1 : ((2 : ℝ) ^ t - 1) * ((𝒳.card : ℝ) * E_exp) ≤
        Real.exp ((t : ℝ) + 1) * ((𝒳.card : ℝ) * E_exp) :=
      mul_le_mul_of_nonneg_right h2t_le_exp (by positivity)
    linarith
  linarith

end MultiOutputHelpers

section MultiOutputTheorems

/-- **Theorem 8.4 (`thm:extr-multi-output`, Repair 1 — general `k - 2t ≥ 5 log₂ n`)**:
for all sufficiently large `n` (`n ≥ 2 ^ 100`), every `d ≥ 6`, `k, t` satisfying
`k - 2t ≥ 5 log₂ n`, every finite family `𝒳` of min-entropy-`≥ k` distributions over `𝔽_2^n`,
and every family `𝒴` whose members are `ε'`-close to convex combinations of `𝒳`, letting
`ε = (2d / (k - 2t)^{1/4})^d + ε' ≤ 1/4`, `t` independent uniformly random polynomials
`p_1, ..., p_t ∈ F2Poly n d` form a `t ε`-extractor for `𝒴` with probability at least
`1 - |𝒳| · exp(3n + t + 1 - 30 (k - 2t)^{d/2} / n²)`. -/
theorem prob_isDetExtractor_multiOutput_ge :
    ∃ N₀ : ℕ, ∀ {n d k t : ℕ}, N₀ ≤ n → 6 ≤ d →
      5 * Real.logb 2 n ≤ ((k - 2 * t : ℕ) : ℝ) →
      ∀ (𝒳 : Finset (PMF (Fin n → ZMod 2)))
        (_h𝒳 : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X)
        (𝒴 : Set (PMF (Fin n → ZMod 2))) {ε' : ℝ}
        (_h𝒴 : ∀ Y ∈ 𝒴, IsCloseToConvexComb (𝒳 : Set _) ε' Y),
      let ε : ℝ := (2 * (d : ℝ) / ((k - 2 * t : ℕ) : ℝ) ^ ((1 : ℝ) / 4)) ^ d + ε'
      ε ≤ 1 / 4 →
      1 - (𝒳.card : ℝ) *
          Real.exp (3 * n + t + 1 - 30 * ((k - 2 * t : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) ≤
        ((Cslib.Probability.PMF.uniformOfFintype (Fin t → F2Poly n d)).toOuterMeasure
          {ps : Fin t → F2Poly n d |
            IsDetExtractor (fun x j => MvPolynomial.eval x (ps j).1) 𝒴 k ((t : ℝ) * ε)}).toReal :=
  ⟨2 ^ 100, fun {n d k t} hn hd hk_log 𝒳 h𝒳 𝒴 {ε'} h𝒴 hε =>
    prob_isDetExtractor_multiOutput_core hn hd hk_log le_rfl
      (by have : (0 : ℝ) ≤ ((k - 2 * t : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
      𝒳 h𝒳 𝒴 h𝒴 hε⟩

/-- **Theorem 8.4 (`thm:extr-multi-output`, Repair 2 — literal `ε` under `t ≤ k / 4`)**:
when additionally `t ≤ k / 4` (so `k - 2t ≥ k / 2`), the same probability lower bound holds with
the paper's literal error parameter `ε = (2d / k^{1/4})^d + ε' ≤ 1/4`. -/
theorem prob_isDetExtractor_multiOutput_quarter_ge :
    ∃ N₀ : ℕ, ∀ {n d k t : ℕ}, N₀ ≤ n → 6 ≤ d →
      4 * t ≤ k → 5 * Real.logb 2 n ≤ ((k - 2 * t : ℕ) : ℝ) →
      ∀ (𝒳 : Finset (PMF (Fin n → ZMod 2)))
        (_h𝒳 : ∀ X ∈ 𝒳, (k : ℝ) ≤ Cslib.Probability.PMF.minEntropy X)
        (𝒴 : Set (PMF (Fin n → ZMod 2))) {ε' : ℝ}
        (_h𝒴 : ∀ Y ∈ 𝒴, IsCloseToConvexComb (𝒳 : Set _) ε' Y),
      let ε : ℝ := (2 * (d : ℝ) / (k : ℝ) ^ ((1 : ℝ) / 4)) ^ d + ε'
      ε ≤ 1 / 4 →
      1 - (𝒳.card : ℝ) *
          Real.exp (3 * n + t + 1 - 30 * ((k - 2 * t : ℕ) : ℝ) ^ ((d : ℝ) / 2) / (n : ℝ) ^ 2) ≤
        ((Cslib.Probability.PMF.uniformOfFintype (Fin t → F2Poly n d)).toOuterMeasure
          {ps : Fin t → F2Poly n d |
            IsDetExtractor (fun x j => MvPolynomial.eval x (ps j).1) 𝒴 k ((t : ℝ) * ε)}).toReal :=
  ⟨2 ^ 100, fun {n d k t} hn hd h4t hk_log 𝒳 h𝒳 𝒴 {ε'} h𝒴 hε =>
    prob_isDetExtractor_multiOutput_core hn hd hk_log
      (by exact_mod_cast Nat.sub_le k (2 * t))
      (by exact_mod_cast (by omega : k ≤ 2 * (k - 2 * t)))
      𝒳 h𝒳 𝒴 h𝒴 hε⟩

end MultiOutputTheorems

end Papers.arxiv_2405_10277
