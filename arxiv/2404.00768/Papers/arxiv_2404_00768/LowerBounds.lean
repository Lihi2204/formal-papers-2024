module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel B. Hopkins, Anqi Li,
   "Adversarially-Robust Inference on Trees via Belief Propagation", arXiv:2404.00768 (v1),
   https://arxiv.org/abs/2404.00768v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00768.Defs

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Theoretic Lower Bounds for Tree Broadcast Adversaries

Top-down tree-marking coupling `π_t`, Hamming-distance truncation bounds against `ρ`-fraction
adversaries, and coin-coupling bounds against `ρ`-semirandom adversaries for `arXiv:2404.00768v1`
(Section 5 and introduction).

## Main declarations
* `markingParam`, `coupledEdgeStepPMF`, `coupledTreeCondPMF`, `coupledTreePMF`,
  `coupledLeavesCondPMF`, `coupledLeavesPMF`: top-down marking coupling, marginals, per-leaf
  disagreement `ε ^ t`, and expected Hamming distance `d ^ t * ε ^ t`.
* `coupledLeavesKernel`, `fractionTruncAdversary`, `thm_non_spread`, `thm_lower_bound_intro`:
  disintegrated `ρ`-fraction truncated adversary (`ε ^ t / ρ` TV bound) and impossibility bounds.
* `stepLeavesPMF`, `semiRandomJointPMF`, `semiRandomAdversaryExact`,
  `semiRandomAdversarySubsample`, `thm_semi_random_info_exact`, `thm_semi_random_info`: exact and
  subsampled zero-TV couplings for `ρ`-semirandom adversaries.
* `errata_semiRandom_threshold_exceeds_one`: witness at `ε = 3 / 4` showing `4ε / (1 + 2ε) > 1`.

## Source correspondence & errata
* Top-down coupling (`main.tex:1885-1937`), `\label{thm:non-spread}` (`1872-1881`),
  `\label{thm:lower-bound-intro}` (`310-316`), `\label{thm:semi-random-info}` (`1940-1948`).
* Section 5 (`main.tex:1897, 1915, 1930, 1941-1947`) uses channel convention `1/2 ± ε` (giving
  `ξ = 4ε / (1 + 2ε)`) rather than Section 1's `(1 ± ε)/2` (`main.tex:278`). Under `(1 ± ε)/2`,
  the exact marking parameter is `markingParam ε = 2ε / (1 + ε) ∈ (0, 1)` on `(0, 1)`, whereas
  `4ε / (1 + 2ε) > 1` on `(1/2, 1)` (`errata_semiRandom_threshold_exceeds_one`); on `(0, 1/2]`,
  subsampling recovers `thm_semi_random_info`. Also `main.tex:1890, 1908` writes `(d - 1)^t` for
  `d^t` leaves and bounds unmarked probability by `ξ^t`, while the exact leaf disagreement is `ε^t`.
-/

public section

namespace Papers.arxiv_2404_00768

open ProbabilityTheory MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### 1. Generic PMF product, marginal, disintegration, and coupling helpers -/

private lemma pmf_map_equiv_apply {α β : Type*} (p : PMF α) (e : α ≃ β) (b : β) :
    p.map e b = p (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)] <;>
    [simp; exact fun a ha ↦ by simp [show b ≠ e a from fun h ↦ ha (by simp [h])]]
private lemma pmf_map_fst_prod {α β : Type*} (p : PMF α) (q : PMF β) :
    (p.prod q).map Prod.fst = p := by
  ext a; rw [PMF.map_fst_apply]; simp [PMF.prod_apply, ENNReal.tsum_mul_left, q.tsum_coe]
private lemma pmf_pi_bind {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (q : ∀ i, α i → PMF (β i)) :
    (PMF.pi p).bind (fun c ↦ PMF.pi fun i ↦ q i (c i)) = PMF.pi fun i ↦ (p i).bind (q i) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  ext g; simp only [PMF.bind_apply, PMF.pi_apply, tsum_fintype, ← Finset.prod_mul_distrib,
    ← Fintype.prod_sum (fun i a ↦ p i a * q i a (g i))]
private lemma pmf_map_pi {ι : Type*} [Fintype ι] {α β : ι → Type*} [∀ i, Finite (α i)]
    (p : ∀ i, PMF (α i)) (f : ∀ i, α i → β i) :
    (PMF.pi p).map (fun c i ↦ f i (c i)) = PMF.pi fun i ↦ (p i).map (f i) := by
  have hpure (y : ∀ i, β i) : PMF.pi (fun i ↦ PMF.pure (y i)) = PMF.pure y := by
    classical
    ext z; rw [PMF.pi_apply, PMF.pure_apply]; split_ifs with h <;> [simp [h]; skip]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])
  simpa [← PMF.bind_pure_comp, Function.comp_def, hpure] using
    pmf_pi_bind p (fun i a ↦ PMF.pure (f i a))
private lemma pmf_map_eval_pi {ι β : Type*} [Fintype ι] [Finite β] (p : ι → PMF β) (i₀ : ι) :
    (PMF.pi p).map (fun c ↦ c i₀) = p i₀ := by
  classical
  let _ : Fintype β := Fintype.ofFinite β; ext a₀; rw [PMF.map_apply, tsum_fintype]
  have hterm (c : ι → β) : (if a₀ = c i₀ then PMF.pi p c else 0) =
      ∏ i, if i = i₀ then (if a₀ = c i then p i (c i) else 0) else p i (c i) := by
    rw [PMF.pi_apply]; by_cases ha : a₀ = c i₀
    · simp only [ha, ↓reduceIte]; exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp_all
    · rw [ite_eq_right ha]; exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [ha])).symm
  have hcol (i : ι) : (∑ a : β, if i = i₀ then (if a₀ = a then p i a else 0) else p i a) =
      if i = i₀ then p i₀ a₀ else 1 := by
    split_ifs with hi <;> [subst hi; skip] <;> simp [(tsum_fintype _).symm.trans (p i).tsum_coe]
  simp_rw [hterm, ← Fintype.prod_sum (fun i a ↦ if i = i₀ then (if a₀ = a then p i a else 0)
    else p i a), hcol, Finset.prod_ite_eq']; simp
private lemma pmf_prod_eq_bind_map {α β : Type*} (u : PMF α) (v : PMF β) :
    u.prod v = u.bind fun a ↦ v.map (Prod.mk a) := by
  classical
  ext ⟨a, b⟩; rw [PMF.prod_apply, PMF.bind_apply, tsum_eq_single a]
  · rw [PMF.map_apply, tsum_eq_single b] <;> [simp; exact fun b' hb' ↦ by simp [hb'.symm]]
  · intro a' ha'; simp [PMF.map_apply, ha'.symm]
private lemma pmf_prod_pi_map {ι : Type*} [Fintype ι] {α β γ : ι → Type*}
    [∀ i, Finite (α i)] [∀ i, Finite (β i)] (p : ∀ i, PMF (α i)) (q : ∀ i, PMF (β i))
    (f : ∀ i, α i → β i → γ i) :
    ((PMF.pi p).prod (PMF.pi q)).map (fun z i ↦ f i (z.1 i) (z.2 i)) =
      PMF.pi fun i ↦ ((p i).prod (q i)).map (fun ab ↦ f i ab.1 ab.2) := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  let _ : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have hsplit : (PMF.pi p).prod (PMF.pi q) =
      (PMF.pi fun i ↦ (p i).prod (q i)).map (fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)) := by
    ext ⟨a, b⟩; rw [PMF.map_apply, tsum_eq_single (fun i ↦ (a i, b i))]
    · simp [PMF.prod_apply, PMF.pi_apply, Finset.prod_mul_distrib]
    · intro g hg; rw [ite_eq_right]; exact fun hEq ↦ hg (funext fun i ↦ Prod.ext
        (congrFun (congrArg Prod.fst hEq) i).symm (congrFun (congrArg Prod.snd hEq) i).symm)
  rw [hsplit, PMF.map_comp]
  exact pmf_map_pi (fun i ↦ (p i).prod (q i)) (fun i ab ↦ f i ab.1 ab.2)
private lemma pmf_bool_prod_map_eq {p : PMF (Bool × Bool)} {f : Bool × Bool → Bool} {q : PMF Bool}
    (h : ∀ c : Bool, ∑ a : Bool, ∑ b : Bool,
      (if c = f (a, b) then (p (a, b)).toReal else 0) = (q c).toReal) : p.map f = q := by
  ext c; rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (p.map f) c),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top q c), ← h c, PMF.map_apply, tsum_fintype,
    Fintype.sum_prod_type, ENNReal.toReal_sum fun _ _ ↦ ENNReal.sum_ne_top.mpr fun _ _ ↦ by
      split_ifs <;> simp [PMF.apply_ne_top]]
  congr 2; ext a; rw [ENNReal.toReal_sum fun _ _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]
  exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> simp_all
private lemma probTvDist_le_toMeasure_real_ne {α : Type*} [MeasurableSpace α]
    (π : PMF (α × α)) {p q : PMF α} (hp : π.map Prod.fst = p) (hq : π.map Prod.snd = q) :
    probTvDist p.toMeasure q.toMeasure ≤ π.toMeasure.real {z : α × α | z.1 ≠ z.2} := by
  have : IsProbabilityMeasure p.toMeasure := PMF.toMeasure.isProbabilityMeasure p
  have hle := tvDist_le_two_mul_measureReal_compl_diagonal (π := π.toMeasure)
    ⟨by change π.toMeasure.map Prod.fst = p.toMeasure
        rw [PMF.toMeasure_map _ _ measurable_fst, hp],
     by change π.toMeasure.map Prod.snd = q.toMeasure
        rw [PMF.toMeasure_map _ _ measurable_snd, hq]⟩
  rw [probTvDist_def, show (Set.diagonal α)ᶜ = {z : α × α | z.1 ≠ z.2} by ext ⟨_, _⟩; rfl] at *
  linarith
private noncomputable def condKernelOfJoint {α β : Type*} (π : PMF (α × β)) (b₀ : α → β)
    (a : α) : PMF β :=
  ⟨fun b ↦ if (π.map Prod.fst) a = 0 then PMF.pure (b₀ a) b else π (a, b) / (π.map Prod.fst) a,
    by by_cases h : (π.map Prod.fst) a = 0
       · simp only [h, ↓reduceIte]
         exact CompleteLattice.summable.hasSum_iff.mpr (PMF.pure (b₀ a)).tsum_coe
       · simp only [h, ↓reduceIte, CompleteLattice.summable.hasSum_iff, ENNReal.div_eq_inv_mul,
           ENNReal.tsum_mul_left]
         rw [← PMF.map_fst_apply π a, ← ENNReal.div_eq_inv_mul,
           ENNReal.div_self h (PMF.apply_ne_top _ a)]⟩
private lemma bind_condKernelOfJoint_mk {α β : Type*} (π : PMF (α × β)) (b₀ : α → β) :
    (π.map Prod.fst).bind (fun a ↦ (condKernelOfJoint π b₀ a).map (Prod.mk a)) = π := by
  classical
  ext ⟨a, b⟩; rw [PMF.bind_apply, tsum_eq_single a]
  · have hmk : (condKernelOfJoint π b₀ a).map (Prod.mk a) (a, b) =
        condKernelOfJoint π b₀ a b := by
      rw [PMF.map_apply, tsum_eq_single b] <;> [simp; exact fun b' hb' ↦ by simp [hb'.symm]]
    rw [hmk]; change _ * (if (π.map Prod.fst) a = 0 then _ else _) = _; split_ifs with ha
    · have hsum := PMF.map_fst_apply π a; rw [ha] at hsum
      rw [ha, le_antisymm ((le_tsum (f := fun b ↦ π (a, b)) b).trans hsum.symm.le) bot_le,
        zero_mul]
    · exact ENNReal.mul_div_cancel' (fun h0 ↦ absurd h0 ha)
        (fun ht ↦ absurd ht (PMF.apply_ne_top _ a))
  · intro a' ha'; simp [PMF.map_apply, ha'.symm]
private lemma bind_condKernelOfJoint {α β : Type*} (π : PMF (α × β)) (b₀ : α → β) :
    (π.map Prod.fst).bind (condKernelOfJoint π b₀) = π.map Prod.snd := by
  have h := congrArg (PMF.map Prod.snd) (bind_condKernelOfJoint_mk π b₀)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at h
  simpa [show (fun x : β ↦ x) = id from rfl, PMF.map_id] using h
private lemma mem_support_condKernelOfJoint {α β : Type*} (π : PMF (α × β)) (b₀ : α → β)
    {a : α} {b : β} (hb : b ∈ (condKernelOfJoint π b₀ a).support) :
    (a, b) ∈ π.support ∨ (π.map Prod.fst a = 0 ∧ b = b₀ a) := by
  rw [PMF.mem_support_iff] at hb; change (if (π.map Prod.fst) a = 0 then _ else _) ≠ 0 at hb
  by_cases ha : (π.map Prod.fst) a = 0
  · refine Or.inr ⟨ha, ?_⟩; by_contra hne; simp [ha, PMF.pure_apply, hne] at hb
  · simp only [ha, ↓reduceIte] at hb
    exact Or.inl ((PMF.mem_support_iff _ _).mpr fun h0 ↦ by simp [h0] at hb)
private lemma pmf_bind_congr_support {α β : Type*} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b; simp only [PMF.bind_apply]; refine tsum_congr fun a ↦ ?_
  by_cases ha : p a = 0 <;> [simp [ha]; rw [h a ((PMF.mem_support_iff _ _).mpr ha)]]
private lemma pmf_prod_bind_map_second {α β γ δ η : Type*} (p : PMF α) (q : PMF β) (r : PMF γ)
    (f : β → γ → δ) (g : α → δ → PMF η) :
    (p.prod q).bind (fun z ↦ r.bind fun w ↦ g z.1 (f z.2 w)) =
      (p.prod ((q.prod r).map fun bw ↦ f bw.1 bw.2)).bind (fun z ↦ g z.1 z.2) := by
  rw [pmf_prod_eq_bind_map p q, pmf_prod_eq_bind_map p _]
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]; congr 1; ext a : 1; ext y
  simp only [PMF.bind_apply, PMF.prod_apply, _root_.tsum_prod', ← ENNReal.tsum_mul_left,
    mul_assoc]

/-! ### 2. Top-down tree-marking coupling `π_t` -/

/-- Exact tree-marking parameter `ξ = 2ε / (1 + ε)` for broadcast correlation `ε`. -/
noncomputable def markingParam (ε : ℝ) : ℝ := 2 * ε / (1 + ε)
theorem markingParam_def (ε : ℝ) : markingParam ε = 2 * ε / (1 + ε) := by rfl
theorem markingParam_mem_Icc {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    markingParam ε ∈ Set.Icc (0 : ℝ) 1 := by
  rw [markingParam_def]; have hden : 0 < 1 + ε := by linarith [hε.1]
  exact ⟨div_nonneg (by linarith [hε.1]) hden.le, (div_le_one hden).mpr (by linarith [hε.2])⟩
theorem markingParam_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    markingParam ε ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [markingParam_def]; have hden : 0 < 1 + ε := by linarith [hε.1]
  exact ⟨div_pos (by linarith [hε.1]) hden, (div_lt_one hden).mpr (by linarith [hε.2])⟩
private noncomputable def coupledEdgeFalseTrue (ε : ℝ) : PMF (Bool × Bool) :=
  (edgeStepPMF ε false).bind fun b' ↦ if b' then PMF.pure (true, true)
    else (coinFlipBitPMF (markingParam ε)).map fun k ↦ if k then (false, true) else (false, false)
/-- Single-edge top-down marking coupling on `Bool × Bool`: matched inputs stay matched;
on `(false, true)`, `false` stays unmarked as `(false, true)` with probability `markingParam ε`. -/
noncomputable def coupledEdgeStepPMF (ε : ℝ) : Bool × Bool → PMF (Bool × Bool)
  | (false, false) => (edgeStepPMF ε false).map fun b' ↦ (b', b')
  | (true, true) => (edgeStepPMF ε true).map fun b' ↦ (b', b')
  | (false, true) => coupledEdgeFalseTrue ε
  | (true, false) => (coupledEdgeFalseTrue ε).map fun q ↦ (!q.1, !q.2)
@[simp] theorem coupledEdgeStepPMF_diag (ε : ℝ) (b : Bool) :
    coupledEdgeStepPMF ε (b, b) = (edgeStepPMF ε b).map fun b' ↦ (b', b') := by cases b <;> rfl
theorem coupledEdgeStepPMF_true_false (ε : ℝ) : coupledEdgeStepPMF ε (true, false) =
    (coupledEdgeStepPMF ε (false, true)).map fun q ↦ (!q.1, !q.2) := by rfl
private lemma coupledEdgeStepPMF_false_true_apply (ε : ℝ) (q : Bool × Bool) :
    coupledEdgeStepPMF ε (false, true) q =
      (if q = (true, true) then edgeStepPMF ε false true else 0) +
      (if q = (false, true) then
        edgeStepPMF ε false false * coinFlipBitPMF (markingParam ε) true else 0) +
      (if q = (false, false) then
        edgeStepPMF ε false false * coinFlipBitPMF (markingParam ε) false else 0) := by
  change coupledEdgeFalseTrue ε q = _
  rw [coupledEdgeFalseTrue, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
  rcases q with ⟨_ | _, _ | _⟩ <;> simp [PMF.map_apply, tsum_fintype]
theorem coupledEdgeStepPMF_false_true_apply_false_true {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    coupledEdgeStepPMF ε (false, true) (false, true) = ENNReal.ofReal ε := by
  have hm := markingParam_mem_Icc hε; rw [coupledEdgeStepPMF_false_true_apply]
  simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, and_false, false_and,
    ↓reduceIte, zero_add, add_zero, edgeStepPMF_self, coinFlipBitPMF_apply_true,
    edgeKeepProb_coe (by linarith [hε.1] : -1 ≤ ε) hε.2,
    edgeKeepProb_coe (by linarith [hm.1] : -1 ≤ 2 * markingParam ε - 1) (by linarith [hm.2])]
  rw [← ENNReal.ofReal_mul (by linarith [hε.1]), markingParam_def]
  congr 1; field_simp [show (1 + ε : ℝ) ≠ 0 by linarith [hε.1]]; ring
theorem coupledEdgeStepPMF_false_true_apply_true_false (ε : ℝ) :
    coupledEdgeStepPMF ε (false, true) (true, false) = 0 := by
  rw [coupledEdgeStepPMF_false_true_apply]; simp
/-- Left marginal of `coupledEdgeStepPMF ε p` is `edgeStepPMF ε p.1`. -/
@[simp] theorem map_fst_coupledEdgeStepPMF (ε : ℝ) (p : Bool × Bool) :
    (coupledEdgeStepPMF ε p).map Prod.fst = edgeStepPMF ε p.1 := by
  have hdiag (b : Bool) : (coupledEdgeStepPMF ε (b, b)).map Prod.fst = edgeStepPMF ε b := by
    rw [coupledEdgeStepPMF_diag, PMF.map_comp]; exact PMF.map_id _
  have hft : (coupledEdgeStepPMF ε (false, true)).map Prod.fst = edgeStepPMF ε false := by
    change (coupledEdgeFalseTrue ε).map Prod.fst = _; rw [coupledEdgeFalseTrue, PMF.map_bind]
    have hb : (fun b' : Bool ↦ (if b' then PMF.pure (true, true) else
        (coinFlipBitPMF (markingParam ε)).map fun k ↦
          if k then (false, true) else (false, false)).map Prod.fst) = PMF.pure := funext fun
      | true => PMF.pure_map _ _
      | false => by
        simp only [Bool.false_eq_true, ↓reduceIte, PMF.map_comp]
        exact (congrArg ((coinFlipBitPMF _).map)
          (funext fun k ↦ by cases k <;> rfl)).trans (PMF.map_const _ false)
    rw [hb, PMF.bind_pure]
  rcases p with ⟨_ | _, _ | _⟩ <;> [exact hdiag false; exact hft; skip; exact hdiag true]
  rw [coupledEdgeStepPMF_true_false, PMF.map_comp,
    show Prod.fst ∘ (fun q : Bool × Bool ↦ (!q.1, !q.2)) = Bool.not ∘ Prod.fst from rfl,
    ← PMF.map_comp, hft, map_not_edgeStepPMF]; rfl
/-- Right marginal of `coupledEdgeStepPMF ε p` is `edgeStepPMF ε p.2` for `ε ∈ [0, 1]`. -/
@[simp] theorem map_snd_coupledEdgeStepPMF {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (p : Bool × Bool) :
    (coupledEdgeStepPMF ε p).map Prod.snd = edgeStepPMF ε p.2 := by
  have hdiag (b : Bool) : (coupledEdgeStepPMF ε (b, b)).map Prod.snd = edgeStepPMF ε b := by
    rw [coupledEdgeStepPMF_diag, PMF.map_comp]; exact PMF.map_id _
  have hε' : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2⟩
  have hm := markingParam_mem_Icc hε
  have hft : (coupledEdgeStepPMF ε (false, true)).map Prod.snd = edgeStepPMF ε true := by
    refine pmf_bool_prod_map_eq fun c ↦ ?_
    simp_rw [coupledEdgeStepPMF_false_true_apply, Fintype.sum_bool]
    simp only [Prod.mk.injEq, Bool.true_eq_false, Bool.false_eq_true, and_self, and_false,
      false_and, ↓reduceIte, zero_add, add_zero, ENNReal.toReal_zero, ENNReal.toReal_mul,
      toReal_edgeStepPMF_of_mem_Icc hε', toReal_coinFlipBitPMF_true hm,
      toReal_coinFlipBitPMF_false hm]
    rw [markingParam_def]; cases c <;> simp <;>
      field_simp [show (1 + ε : ℝ) ≠ 0 by linarith [hε.1]] <;> ring
  rcases p with ⟨_ | _, _ | _⟩ <;> [exact hdiag false; exact hft; skip; exact hdiag true]
  rw [coupledEdgeStepPMF_true_false, PMF.map_comp,
    show Prod.snd ∘ (fun q : Bool × Bool ↦ (!q.1, !q.2)) = Bool.not ∘ Prod.snd from rfl,
    ← PMF.map_comp, hft, map_not_edgeStepPMF]; rfl
/-- Disagreement probability of `coupledEdgeStepPMF ε (b, b)` is `0`. -/
theorem coupledEdgeStepPMF_diag_toMeasure_ne (ε : ℝ) (b : Bool) :
    (coupledEdgeStepPMF ε (b, b)).toMeasure {q : Bool × Bool | q.1 ≠ q.2} = 0 := by
  rw [coupledEdgeStepPMF_diag, ← PMF.toMeasure_map _ _ (measurable_of_finite _),
    Measure.map_apply (measurable_of_finite _) MeasurableSet.of_discrete]; simp
/-- Disagreement probability of `coupledEdgeStepPMF ε (false, true)` is `ENNReal.ofReal ε`. -/
theorem coupledEdgeStepPMF_false_true_toMeasure_ne {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (coupledEdgeStepPMF ε (false, true)).toMeasure {q : Bool × Bool | q.1 ≠ q.2} =
      ENNReal.ofReal ε := by
  rw [show {q : Bool × Bool | q.1 ≠ q.2} = (({(false, true), (true, false)} : Finset _) : Set _)
      from by ext ⟨_ | _, _ | _⟩ <;> simp, PMF.toMeasure_apply_finset,
    Finset.sum_insert (by simp), Finset.sum_singleton,
    coupledEdgeStepPMF_false_true_apply_false_true hε,
    coupledEdgeStepPMF_false_true_apply_true_false, add_zero]
/-- Conditional top-down tree-marking coupling on `TreeNode (Fin d) t → Bool` from `p`. -/
noncomputable def coupledTreeCondPMF (d : ℕ) (ε : ℝ) :
    ∀ t : ℕ, Bool × Bool → PMF ((TreeNode (Fin d) t → Bool) × (TreeNode (Fin d) t → Bool))
  | 0, p => PMF.pure (fun _ ↦ p.1, fun _ ↦ p.2)
  | t + 1, p =>
    (PMF.pi fun _ : Fin d ↦ (coupledEdgeStepPMF ε p).bind (coupledTreeCondPMF d ε t)).map
      fun f ↦ ((TreeNode.consEquiv (Fin d) Bool t).symm (p.1, fun i ↦ (f i).1),
               (TreeNode.consEquiv (Fin d) Bool t).symm (p.2, fun i ↦ (f i).2))
@[simp] theorem coupledTreeCondPMF_zero (d : ℕ) (ε : ℝ) (p : Bool × Bool) :
    coupledTreeCondPMF d ε 0 p = PMF.pure (fun _ ↦ p.1, fun _ ↦ p.2) := by rfl
/-- Top-down tree-marking coupling `π_t` starting from root spins `(false, true)`. -/
noncomputable def coupledTreePMF (d : ℕ) (ε : ℝ) (t : ℕ) :
    PMF ((TreeNode (Fin d) t → Bool) × (TreeNode (Fin d) t → Bool)) :=
  coupledTreeCondPMF d ε t (false, true)
theorem coupledTreePMF_def (d : ℕ) (ε : ℝ) (t : ℕ) :
    coupledTreePMF d ε t = coupledTreeCondPMF d ε t (false, true) := by rfl
/-- Leaf restriction of `coupledTreeCondPMF d ε t p` to `LeafVec d t × LeafVec d t`. -/
noncomputable def coupledLeavesCondPMF (d : ℕ) (ε : ℝ) (t : ℕ) (p : Bool × Bool) :
    PMF (LeafVec d t × LeafVec d t) :=
  (coupledTreeCondPMF d ε t p).map fun ωp ↦ (leafConfigOfTree ωp.1, leafConfigOfTree ωp.2)
theorem coupledLeavesCondPMF_def (d : ℕ) (ε : ℝ) (t : ℕ) (p : Bool × Bool) :
    coupledLeavesCondPMF d ε t p = (coupledTreeCondPMF d ε t p).map
      fun ωp ↦ (leafConfigOfTree ωp.1, leafConfigOfTree ωp.2) := by rfl
/-- Leaf restriction `coupledLeavesPMF` of the tree-marking coupling `coupledTreePMF`. -/
noncomputable def coupledLeavesPMF (d : ℕ) (ε : ℝ) (t : ℕ) : PMF (LeafVec d t × LeafVec d t) :=
  (coupledTreePMF d ε t).map fun ωp ↦ (leafConfigOfTree ωp.1, leafConfigOfTree ωp.2)
theorem coupledLeavesPMF_def (d : ℕ) (ε : ℝ) (t : ℕ) :
    coupledLeavesPMF d ε t = (coupledTreePMF d ε t).map
      fun ωp ↦ (leafConfigOfTree ωp.1, leafConfigOfTree ωp.2) := by rfl
@[simp] theorem coupledLeavesCondPMF_zero (d : ℕ) (ε : ℝ) (p : Bool × Bool) :
    coupledLeavesCondPMF d ε 0 p = PMF.pure (fun _ ↦ p.1, fun _ ↦ p.2) := by
  rw [coupledLeavesCondPMF_def, coupledTreeCondPMF_zero, PMF.pure_map]; rfl
theorem coupledLeavesCondPMF_succ (d : ℕ) (ε : ℝ) (t : ℕ) (p : Bool × Bool) :
    coupledLeavesCondPMF d ε (t + 1) p =
      (PMF.pi fun _ : Fin d ↦ (coupledEdgeStepPMF ε p).bind (coupledLeavesCondPMF d ε t)).map
        fun g ↦ ((leafConsEquiv (Fin d) Bool t).symm (fun i ↦ (g i).1),
                 (leafConsEquiv (Fin d) Bool t).symm (fun i ↦ (g i).2)) := by
  rw [coupledLeavesCondPMF_def, coupledTreeCondPMF, PMF.map_comp]
  have hcomp :
      ((fun ωp : (TreeNode (Fin d) (t + 1) → Bool) × (TreeNode (Fin d) (t + 1) → Bool) ↦
        (leafConfigOfTree ωp.1, leafConfigOfTree ωp.2)) ∘
      fun f : Fin d → (TreeNode (Fin d) t → Bool) × (TreeNode (Fin d) t → Bool) ↦
        ((TreeNode.consEquiv (Fin d) Bool t).symm (p.1, fun i ↦ (f i).1),
         (TreeNode.consEquiv (Fin d) Bool t).symm (p.2, fun i ↦ (f i).2))) =
      (fun g : Fin d → LeafVec d t × LeafVec d t ↦
        ((leafConsEquiv (Fin d) Bool t).symm (fun i ↦ (g i).1),
         (leafConsEquiv (Fin d) Bool t).symm (fun i ↦ (g i).2))) ∘
      (fun f (i : Fin d) ↦ (leafConfigOfTree (f i).1, leafConfigOfTree (f i).2)) := by
    ext f v <;> dsimp only [Function.comp_apply] <;>
      rw [leafConfigOfTree_apply, leafConsEquiv_symm_apply, ← Fin.cons_self_tail v,
        ← TreeNode.child_leaf, TreeNode.consEquiv_symm_child] <;> rfl
  rw [hcomp, ← PMF.map_comp]; congr 1
  refine (pmf_map_pi (fun _ : Fin d ↦ (coupledEdgeStepPMF ε p).bind (coupledTreeCondPMF d ε t))
    (fun _ x ↦ (leafConfigOfTree x.1, leafConfigOfTree x.2))).trans ?_
  simp_rw [PMF.map_bind, ← coupledLeavesCondPMF_def]
/-- Left marginal of `coupledLeavesCondPMF d ε t p` is `leafBroadcastCondPMF (Fin d) ε t p.1`. -/
@[simp] theorem map_fst_coupledLeavesCondPMF (d : ℕ) (ε : ℝ) : ∀ (t : ℕ) (p : Bool × Bool),
    (coupledLeavesCondPMF d ε t p).map Prod.fst = leafBroadcastCondPMF (Fin d) ε t p.1
  | 0, p => by rw [coupledLeavesCondPMF_zero, leafBroadcastCondPMF_zero, PMF.pure_map]
  | t + 1, p => by
    rw [coupledLeavesCondPMF_succ, leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp]
    change (PMF.pi _).map ((leafConsEquiv (Fin d) Bool t).symm ∘
      fun (g : Fin d → LeafVec d t × LeafVec d t) i ↦ (g i).1) = _
    rw [← PMF.map_comp, pmf_map_pi]; simp_rw [PMF.map_bind, map_fst_coupledLeavesCondPMF d ε t]
    rw [← map_fst_coupledEdgeStepPMF ε p, PMF.bind_map]; rfl
/-- Right marginal of `coupledLeavesCondPMF d ε t p` is `leafBroadcastCondPMF (Fin d) ε t p.2`. -/
@[simp] theorem map_snd_coupledLeavesCondPMF (d : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (t : ℕ) (p : Bool × Bool),
      (coupledLeavesCondPMF d ε t p).map Prod.snd = leafBroadcastCondPMF (Fin d) ε t p.2
  | 0, p => by rw [coupledLeavesCondPMF_zero, leafBroadcastCondPMF_zero, PMF.pure_map]
  | t + 1, p => by
    rw [coupledLeavesCondPMF_succ, leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp]
    change (PMF.pi _).map ((leafConsEquiv (Fin d) Bool t).symm ∘
      fun (g : Fin d → LeafVec d t × LeafVec d t) i ↦ (g i).2) = _
    rw [← PMF.map_comp, pmf_map_pi]; simp_rw [PMF.map_bind, map_snd_coupledLeavesCondPMF d hε t]
    rw [← map_snd_coupledEdgeStepPMF hε p, PMF.bind_map]; rfl
/-- Left marginal of `coupledLeavesPMF d ε t` is `leafBroadcastCondPMF (Fin d) ε t false`. -/
@[simp] theorem map_fst_coupledLeavesPMF (d : ℕ) (ε : ℝ) (t : ℕ) :
    (coupledLeavesPMF d ε t).map Prod.fst = leafBroadcastCondPMF (Fin d) ε t false :=
  map_fst_coupledLeavesCondPMF d ε t (false, true)
/-- Right marginal of `coupledLeavesPMF d ε t` is `leafBroadcastCondPMF (Fin d) ε t true`. -/
@[simp] theorem map_snd_coupledLeavesPMF (d : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (coupledLeavesPMF d ε t).map Prod.snd = leafBroadcastCondPMF (Fin d) ε t true :=
  map_snd_coupledLeavesCondPMF d hε t (false, true)
/-- Support invariant: under `coupledLeavesCondPMF d ε t p` with `p.1 ≤ p.2`, `q.1 ≤ q.2`. -/
theorem coupledLeavesCondPMF_fst_le_snd {d : ℕ} {ε : ℝ} : ∀ {t : ℕ} {p : Bool × Bool}
    {q : LeafVec d t × LeafVec d t}, p.1 ≤ p.2 → q ∈ (coupledLeavesCondPMF d ε t p).support →
      ∀ v : Fin t → Fin d, q.1 v ≤ q.2 v
  | 0, _, _, hp, hq, _ => by
    rw [coupledLeavesCondPMF_zero, PMF.support_pure, Set.mem_singleton_iff] at hq; exact hq ▸ hp
  | t + 1, p, q, hp, hq, v => by
    rw [coupledLeavesCondPMF_succ, PMF.support_map] at hq; rcases hq with ⟨g, hg, rfl⟩
    rw [PMF.support_pi, Set.mem_pi] at hg
    have hgi := hg (v 0) (Set.mem_univ _); rw [PMF.support_bind] at hgi
    rcases Set.mem_iUnion₂.mp hgi with ⟨r, hr_edge, hgr⟩
    have hr_le : r.1 ≤ r.2 := by
      rcases p with ⟨_ | _, _ | _⟩ <;> rcases r with ⟨_ | _, _ | _⟩ <;>
        simp_all [coupledEdgeStepPMF_diag, PMF.support_map,
          coupledEdgeStepPMF_false_true_apply_true_false]
    exact coupledLeavesCondPMF_fst_le_snd hr_le hgr (Fin.tail v)
/-- Under `coupledLeavesPMF d ε t`, every pair `(y, y')` in the support satisfies `y ≤ y'`. -/
theorem coupledLeavesPMF_fst_le_snd {d t : ℕ} {ε : ℝ} {q : LeafVec d t × LeafVec d t}
    (hq : q ∈ (coupledLeavesPMF d ε t).support) (v : Fin t → Fin d) : q.1 v ≤ q.2 v :=
  coupledLeavesCondPMF_fst_le_snd (by decide) hq v
private lemma coupledLeavesCondPMF_eval_ne_bool (d : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (t : ℕ) (p : Bool × Bool) (v : Fin t → Fin d),
      ((coupledLeavesCondPMF d ε t p).map fun q ↦ bne (q.1 v) (q.2 v)) true =
        if p.1 = p.2 then 0 else ENNReal.ofReal (ε ^ t)
  | 0, p, _ => by
    rw [coupledLeavesCondPMF_zero, PMF.pure_map, PMF.pure_apply]
    by_cases hp : p.1 = p.2 <;> simp [hp]
  | t + 1, p, v => by
    rw [coupledLeavesCondPMF_succ, PMF.map_comp]
    change ((PMF.pi _).map ((fun q : LeafVec d t × LeafVec d t ↦
      bne (q.1 (Fin.tail v)) (q.2 (Fin.tail v))) ∘
        fun g : Fin d → LeafVec d t × LeafVec d t ↦ g (v 0))) true = _
    rw [← PMF.map_comp, pmf_map_eval_pi, PMF.map_bind, PMF.bind_apply, tsum_fintype,
      Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
    simp_rw [coupledLeavesCondPMF_eval_ne_bool d hε t _ (Fin.tail v)]
    have hpow : ENNReal.ofReal ε * ENNReal.ofReal (ε ^ t) = ENNReal.ofReal (ε ^ (t + 1)) := by
      rw [← ENNReal.ofReal_mul hε.1, pow_succ']
    rcases p with ⟨_ | _, _ | _⟩ <;>
      simp [coupledEdgeStepPMF_diag, PMF.map_apply, coupledEdgeStepPMF_true_false,
        tsum_fintype, Fintype.sum_prod_type, coupledEdgeStepPMF_false_true_apply_true_false,
        coupledEdgeStepPMF_false_true_apply_false_true hε, hpow]
/-- Per-leaf disagreement probability under `coupledLeavesPMF d ε t` equals `ε ^ t`. -/
theorem coupledLeavesPMF_toMeasure_real_ne (d t : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (v : Fin t → Fin d) :
    (coupledLeavesPMF d ε t).toMeasure.real {q : LeafVec d t × LeafVec d t | q.1 v ≠ q.2 v} =
      ε ^ t := by
  have hmap : {q : LeafVec d t × LeafVec d t | q.1 v ≠ q.2 v} =
      (fun q : LeafVec d t × LeafVec d t ↦ bne (q.1 v) (q.2 v)) ⁻¹' {true} := by ext q; simp
  rw [hmap, ← map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton true),
    PMF.toMeasure_map _ _ (measurable_of_finite _), Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), coupledLeavesPMF_def,
    coupledTreePMF_def, ← coupledLeavesCondPMF_def,
    coupledLeavesCondPMF_eval_ne_bool d hε t (false, true) v]
  simp [ENNReal.toReal_ofReal (pow_nonneg hε.1 t)]
/-- Expected Hamming distance under `coupledLeavesPMF d ε t` equals `d ^ t * ε ^ t`. -/
theorem integral_hammingDist_coupledLeavesPMF (d t : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∫ q, (hammingDist q.1 q.2 : ℝ) ∂(coupledLeavesPMF d ε t).toMeasure = (d : ℝ) ^ t * ε ^ t := by
  have hhd (q : LeafVec d t × LeafVec d t) : (hammingDist q.1 q.2 : ℝ) =
      ∑ v : Fin t → Fin d, Set.indicator {p : LeafVec d t × LeafVec d t | p.1 v ≠ p.2 v} 1 q := by
    rw [hammingDist, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by by_cases hv : q.1 v ≠ q.2 v <;> simp [hv]
  simp_rw [hhd]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_indicator_one MeasurableSet.of_discrete,
    coupledLeavesPMF_toMeasure_real_ne d t hε, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

/-! ### 3. `ρ`-fraction adversary lower bounds (`thm:non-spread`, `thm:lower-bound-intro`) -/

/-- Disintegrated conditional transition kernel `κ : LeafVec d t → PMF (LeafVec d t)` from
`coupledLeavesPMF d ε t`. -/
noncomputable def coupledLeavesKernel (d : ℕ) (ε : ℝ) (t : ℕ) (σ : LeafVec d t) :
    PMF (LeafVec d t) := condKernelOfJoint (coupledLeavesPMF d ε t) id σ
theorem bind_coupledLeavesKernel (d : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    (leafBroadcastCondPMF (Fin d) ε t false).bind (coupledLeavesKernel d ε t) =
      leafBroadcastCondPMF (Fin d) ε t true := by
  have h := bind_condKernelOfJoint (coupledLeavesPMF d ε t) id
  rwa [map_fst_coupledLeavesPMF, map_snd_coupledLeavesPMF d hε] at h
/-- `ρ`-fraction truncated adversary built from `coupledLeavesKernel d ε t`, aborting to `σ`
whenever the coupled proposal `σ'` exceeds Hamming radius `ρ * d ^ t`. -/
noncomputable def fractionTruncAdversary (d t : ℕ) (ε ρ : ℝ) (σ : LeafVec d t) :
    PMF (LeafVec d t) :=
  (coupledLeavesKernel d ε t σ).bind fun σ' ↦
    if (hammingDist σ σ' : ℝ) ≤ ρ * (d : ℝ) ^ t then PMF.pure σ' else PMF.pure σ
theorem fractionTruncAdversary_def (d t : ℕ) (ε ρ : ℝ) (σ : LeafVec d t) :
    fractionTruncAdversary d t ε ρ σ = (coupledLeavesKernel d ε t σ).bind fun σ' ↦
      if (hammingDist σ σ' : ℝ) ≤ ρ * (d : ℝ) ^ t then PMF.pure σ' else PMF.pure σ := by rfl
theorem isFractionAdversary_fractionTruncAdversary (d t : ℕ) (ε : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsFractionAdversary ρ (fractionTruncAdversary d t ε ρ) := by
  rw [isFractionAdversary_iff]; intro σ τ hτ
  rw [fractionTruncAdversary_def, PMF.support_bind] at hτ
  rcases Set.mem_iUnion₂.mp hτ with ⟨σ', _, hmem⟩
  split_ifs at hmem with hle
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hmem; rwa [hmem]
  · rw [PMF.support_pure, Set.mem_singleton_iff] at hmem
    rw [hmem, hammingDist_self, Nat.cast_zero]; positivity
/-- Markov TV distance bound `ε ^ t / ρ` for `fractionTruncAdversary d t ε ρ`. -/
theorem probTvDist_fractionTruncAdversary_le (d t : ℕ) (hd : 1 ≤ d) {ε ρ : ℝ}
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hρ : 0 < ρ) :
    probTvDist (leafBroadcastCondMeasure (Fin d) ε t true)
      (((leafBroadcastCondPMF (Fin d) ε t false).bind
        (fractionTruncAdversary d t ε ρ)).toMeasure) ≤ ε ^ t / ρ := by
  let Γ : PMF (LeafVec d t × LeafVec d t) := (coupledLeavesPMF d ε t).map fun q ↦
    (q.2, if (hammingDist q.1 q.2 : ℝ) ≤ ρ * (d : ℝ) ^ t then q.2 else q.1)
  have hfst : Γ.map Prod.fst = leafBroadcastCondPMF (Fin d) ε t true :=
    (PMF.map_comp _ _ _).trans (map_snd_coupledLeavesPMF d hε t)
  have hsnd : Γ.map Prod.snd =
      (leafBroadcastCondPMF (Fin d) ε t false).bind (fractionTruncAdversary d t ε ρ) := by
    have hdis := bind_condKernelOfJoint_mk (coupledLeavesPMF d ε t) id
    rw [map_fst_coupledLeavesPMF] at hdis; dsimp only [Γ]; conv_lhs => rw [← hdis]
    rw [PMF.map_comp, PMF.map_bind]; congr 1; ext σ : 1
    rw [PMF.map_comp, fractionTruncAdversary_def, ← PMF.bind_pure_comp]
    congr 1; ext σ' : 1; dsimp only [Function.comp_def]; split_ifs <;> rfl
  rw [leafBroadcastCondMeasure_def]; refine (probTvDist_le_toMeasure_real_ne Γ hfst hsnd).trans ?_
  have hΓ_le : Γ.toMeasure.real {z : LeafVec d t × LeafVec d t | z.1 ≠ z.2} ≤
      (coupledLeavesPMF d ε t).toMeasure.real
        {q : LeafVec d t × LeafVec d t | ρ * (d : ℝ) ^ t ≤ (hammingDist q.1 q.2 : ℝ)} := by
    dsimp only [Γ]; rw [← PMF.toMeasure_map _ _ (measurable_of_finite _),
      map_measureReal_apply (measurable_of_finite _) MeasurableSet.of_discrete]
    refine measureReal_mono (fun q hq ↦ ?_) (measure_ne_top _ _)
    by_contra hnot
    change q.2 ≠ (if (hammingDist q.1 q.2 : ℝ) ≤ ρ * (d : ℝ) ^ t then q.2 else q.1) at hq
    change ¬(ρ * (d : ℝ) ^ t ≤ (hammingDist q.1 q.2 : ℝ)) at hnot
    split_ifs at hq with hle <;> [exact hq rfl; linarith]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (coupledLeavesPMF d ε t).toMeasure)
    (ae_of_all _ fun q ↦ Nat.cast_nonneg (hammingDist q.1 q.2)) Integrable.of_finite
    (ρ * (d : ℝ) ^ t)
  rw [integral_hammingDist_coupledLeavesPMF d t hε] at hmarkov
  have hd_pos : (0 : ℝ) < (d : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr (by omega)) t
  refine hΓ_le.trans (((le_div_iff₀' (mul_pos hρ hd_pos)).mpr
    (by simpa [measureReal_def] using hmarkov)).trans_eq ?_)
  field_simp [hd_pos.ne', hρ.ne']
/-- **Section 5 impossibility for `ρ`-fraction adversaries:**
for any `ρ > 0`, `1 ≤ d`, and `ε ∈ (0, 1)`, there exist `c_decay > 0` and `t_0` such that for all
`t ≥ t_0` a `ρ`-fraction adversary drives the root-`true` vs corrupted root-`false` TV distance
below `exp (-c_decay * t)`. -/
theorem thm_non_spread (ρ : ℝ) (d : ℕ) (ε : ℝ) (hρ : 0 < ρ) (hd : 1 ≤ d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c_decay > 0, ∃ t_0 : ℕ, ∀ t ≥ t_0,
      ∃ A : LeafVec d t → PMF (LeafVec d t),
        IsFractionAdversary ρ A ∧
        probTvDist (leafBroadcastCondMeasure (Fin d) ε t true)
          (((leafBroadcastCondPMF (Fin d) ε t false).bind A).toMeasure) ≤
            Real.exp (-(c_decay * (t : ℝ))) := by
  let c_decay : ℝ := -(Real.log ε) / 2
  have hc : 0 < c_decay := div_pos (neg_pos.mpr (Real.log_neg hε.1 hε.2)) two_pos
  obtain ⟨t_0, ht_0⟩ := exists_nat_ge ((1 / ρ) / c_decay)
  refine ⟨c_decay, hc, t_0, fun t ht ↦
    ⟨fractionTruncAdversary d t ε ρ, isFractionAdversary_fractionTruncAdversary d t ε hρ.le, ?_⟩⟩
  have hexp_le : Real.exp (-(c_decay * (t : ℝ))) ≤ ρ := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hρ]
    have h1 : 1 / ρ ≤ (t : ℝ) * c_decay := (div_le_iff₀ hc).mp (ht_0.trans (Nat.cast_le.mpr ht))
    simpa [one_div, mul_comm] using
      h1.trans (by linarith [Real.add_one_le_exp ((t : ℝ) * c_decay)])
  have hpow : ε ^ t = Real.exp (-(c_decay * (t : ℝ))) * Real.exp (-(c_decay * (t : ℝ))) := by
    rw [← Real.exp_log hε.1, ← Real.exp_nat_mul, show (t : ℝ) * Real.log ε =
      -(c_decay * (t : ℝ)) + -(c_decay * (t : ℝ)) by dsimp only [c_decay]; ring, Real.exp_add]
  refine (probTvDist_fractionTruncAdversary_le d t hd ⟨hε.1.le, hε.2.le⟩ hρ).trans ?_
  rw [hpow, mul_div_right_comm]
  exact mul_le_of_le_one_left (Real.exp_pos _).le ((div_le_one hρ).mpr hexp_le)
/-- **Introduction impossibility theorem:**
there exist `ε_star ∈ (0, 1)`, `c_frac > 0`, and `c_decay > 0` such that for all `1 ≤ d` and
`ε ∈ (0, ε_star)`, an `ε ^ (c_frac * t)`-fraction adversary achieves TV distance
`≤ exp (-c_decay * t)` for all sufficiently large `t`. -/
theorem thm_lower_bound_intro :
    ∃ ε_star ∈ Set.Ioo (0 : ℝ) 1, ∃ c_frac c_decay : ℝ, 0 < c_frac ∧ 0 < c_decay ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ ε ∈ Set.Ioo (0 : ℝ) ε_star,
        ∃ t_0 : ℕ, ∀ t ≥ t_0,
          ∃ A : LeafVec d t → PMF (LeafVec d t),
            IsFractionAdversary (ε ^ (c_frac * (t : ℝ))) A ∧
            probTvDist (leafBroadcastCondMeasure (Fin d) ε t true)
              (((leafBroadcastCondPMF (Fin d) ε t false).bind A).toMeasure) ≤
                Real.exp (-(c_decay * (t : ℝ))) := by
  refine ⟨1 / 4, by norm_num, 1 / 2, 1 / 2, by norm_num, by norm_num, fun d hd ε hε ↦
    ⟨0, fun t _ ↦ ?_⟩⟩
  let ρ : ℝ := ε ^ ((1 / 2 : ℝ) * (t : ℝ)); have hρ : 0 < ρ := Real.rpow_pos_of_pos hε.1 _
  refine ⟨fractionTruncAdversary d t ε ρ,
    isFractionAdversary_fractionTruncAdversary d t ε hρ.le, ?_⟩
  have htv := probTvDist_fractionTruncAdversary_le d t hd ⟨hε.1.le, by linarith [hε.2]⟩ hρ
  have hdiv : ε ^ t / ρ = ε ^ ((1 / 2 : ℝ) * (t : ℝ)) := by
    dsimp only [ρ]; rw [← Real.rpow_natCast ε t, ← Real.rpow_sub hε.1]; congr 1; ring
  have hq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have hh := Real.add_one_le_exp (-(1 / 2 : ℝ))
    rw [show (-1 : ℝ) = -(1 / 2) + -(1 / 2) by norm_num, Real.exp_add]; nlinarith
  have hrpow := Real.rpow_le_rpow hε.1.le (hε.2.le.trans hq) (by positivity : 0 ≤ (1 / 2 : ℝ) * t)
  exact htv.trans (hdiv ▸ hrpow.trans_eq (by rw [← Real.exp_mul]; congr 1; ring))

/-! ### 4. `ρ`-semirandom adversary lower bounds -/

/-- One-step bottom-up leaf transition kernel sending level-`r` spins `y` to level-`(r + 1)`
leaf spins via independent draws from `edgeStepPMF ε (y (Fin.init v))`. -/
noncomputable def stepLeavesPMF (d r : ℕ) (ε : ℝ) (y : LeafVec d r) : PMF (LeafVec d (r + 1)) :=
  PMF.pi fun v : Fin (r + 1) → Fin d ↦ edgeStepPMF ε (y (Fin.init v))
theorem stepLeavesPMF_def (d r : ℕ) (ε : ℝ) (y : LeafVec d r) :
    stepLeavesPMF d r ε y =
      PMF.pi fun v : Fin (r + 1) → Fin d ↦ edgeStepPMF ε (y (Fin.init v)) := by rfl
/-- Bottom-up transition identity: extending `leafBroadcastCondPMF (Fin d) ε r b` by
`stepLeavesPMF d r ε` yields `leafBroadcastCondPMF (Fin d) ε (r + 1) b`. -/
theorem bind_stepLeavesPMF_leafBroadcastCondPMF (d : ℕ) (ε : ℝ) : ∀ (r : ℕ) (b : Bool),
    (leafBroadcastCondPMF (Fin d) ε r b).bind (stepLeavesPMF d r ε) =
      leafBroadcastCondPMF (Fin d) ε (r + 1) b
  | 0, b => by
    rw [leafBroadcastCondPMF_zero, PMF.pure_bind, leafBroadcastCondPMF_succ_eq_pi_bind,
      show (edgeStepPMF ε b).bind (leafBroadcastCondPMF (Fin d) ε 0) =
        (edgeStepPMF ε b).map (fun c (_ : Fin 0 → Fin d) ↦ c) by rw [← PMF.bind_pure_comp]; rfl,
      ← pmf_map_pi, PMF.map_comp]
    let e₀ : (Fin d → Bool) ≃ LeafVec d 1 :=
      ⟨fun g v ↦ g (v 0), fun σ i ↦ σ (Fin.cons i Fin.elim0), fun _ ↦ rfl,
       fun σ ↦ funext fun v ↦ congrArg σ (funext fun k ↦ by fin_cases k; rfl)⟩
    change stepLeavesPMF d 0 ε (fun _ ↦ b) = (PMF.pi fun _ ↦ edgeStepPMF ε b).map e₀
    ext σ_L; rw [pmf_map_equiv_apply _ e₀ σ_L, stepLeavesPMF_def, PMF.pi_apply, PMF.pi_apply,
      ← (Fin.consEquiv (fun _ : Fin 1 ↦ Fin d)).prod_comp, Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Fintype.prod_unique, Subsingleton.elim (default : Fin 0 → Fin d) Fin.elim0]; rfl
  | r + 1, b => by
    let e := leafConsEquiv (Fin d) Bool (r + 1)
    suffices h : ((leafBroadcastCondPMF (Fin d) ε (r + 1) b).bind
        (stepLeavesPMF d (r + 1) ε)).map e = (leafBroadcastCondPMF (Fin d) ε (r + 2) b).map e by
      simpa [PMF.map_comp, Equiv.symm_comp_self, PMF.map_id] using congrArg (PMF.map e.symm) h
    have hstep (y : LeafVec d (r + 1)) : (stepLeavesPMF d (r + 1) ε y).map e =
        PMF.pi fun i : Fin d ↦ stepLeavesPMF d r ε (childLeafSlice y i) := by
      ext g; rw [pmf_map_equiv_apply _ e g, stepLeavesPMF_def, PMF.pi_apply, PMF.pi_apply,
        ← (Fin.consEquiv (fun _ : Fin (r + 2) ↦ Fin d)).prod_comp, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [stepLeavesPMF_def, PMF.pi_apply]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      have hinit : Fin.init (Fin.cons i w : Fin (r + 2) → Fin d) =
          Fin.cons i (Fin.init w) := by ext k; cases k using Fin.cases <;> rfl
      simp [e, hinit]
    rw [PMF.map_bind]; simp_rw [hstep]; conv_lhs => rw [leafBroadcastCondPMF_succ_eq_pi_bind]
    rw [PMF.bind_map]; dsimp only [Function.comp_def]
    simp only [childLeafSlice_leafConsEquiv_symm]; rw [pmf_pi_bind]
    simp_rw [PMF.bind_bind, bind_stepLeavesPMF_leafBroadcastCondPMF d ε r]
    rw [leafBroadcastCondPMF_succ_eq_pi_bind, PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]
private def semiRandomNextLeaf {d r : ℕ} (y_r y'_r : LeafVec d r)
    (y_L x : LeafVec d (r + 1)) : LeafVec d (r + 1) :=
  fun v ↦ if y_r (Fin.init v) = y'_r (Fin.init v) then y_L v else y_L v || x v
private lemma semiRandomNextLeaf_admissible {d r : ℕ} (y_r y'_r : LeafVec d r)
    (y_L x : LeafVec d (r + 1)) :
    SemirandomAdmissible y_L x (semiRandomNextLeaf y_r y'_r y_L x) := by
  rw [semirandomAdmissible_iff]; intro v hv; simp [semiRandomNextLeaf, hv]
private lemma map_semiRandomNextLeaf_step {d r : ℕ} {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    {y_r y'_r : LeafVec d r} (hle : ∀ w, y_r w ≤ y'_r w) :
    ((stepLeavesPMF d r ε y_r).prod (coinFlipPMF d (r + 1) (markingParam ε))).map
        (fun p ↦ semiRandomNextLeaf y_r y'_r p.1 p.2) =
      stepLeavesPMF d r ε y'_r := by
  rw [stepLeavesPMF_def, coinFlipPMF_def, stepLeavesPMF_def]
  change (((PMF.pi _).prod (PMF.pi _)).map
      fun (z : LeafVec d (r + 1) × LeafVec d (r + 1)) v ↦
        if y_r (Fin.init v) = y'_r (Fin.init v) then z.1 v else z.1 v || z.2 v) = _
  rw [pmf_prod_pi_map (fun v : Fin (r + 1) → Fin d ↦ edgeStepPMF ε (y_r (Fin.init v)))
    (fun _ ↦ coinFlipBitPMF (markingParam ε))
    (fun v a b ↦ if y_r (Fin.init v) = y'_r (Fin.init v) then a else a || b)]
  congr 1; ext v : 1; have hv := hle (Fin.init v)
  by_cases heqv : y_r (Fin.init v) = y'_r (Fin.init v)
  · simp only [heqv, ↓reduceIte]; exact pmf_map_fst_prod _ _
  · have hft := (by decide : ∀ a b : Bool, a ≤ b → a ≠ b → a = false ∧ b = true) _ _ hv heqv
    simp only [hft.1, hft.2, Bool.false_eq_true, ↓reduceIte]
    have hε' : ε ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hε.1], hε.2⟩
    have hm := markingParam_mem_Icc hε
    refine pmf_bool_prod_map_eq fun c ↦ ?_
    simp_rw [PMF.prod_apply, ENNReal.toReal_mul, Fintype.sum_bool,
      toReal_edgeStepPMF_of_mem_Icc hε', toReal_coinFlipBitPMF_true hm,
      toReal_coinFlipBitPMF_false hm]
    rw [markingParam_def]; cases c <;> simp <;>
      field_simp [show (1 + ε : ℝ) ≠ 0 by linarith [hε.1]] <;> ring
/-- Joint coupling `((y_L, x), y'_L)` of `leafBroadcastCondPMF (Fin d) ε (r + 1) false`,
`coinFlipPMF d (r + 1) (markingParam ε)`, and `leafBroadcastCondPMF (Fin d) ε (r + 1) true` such
that `SemirandomAdmissible y_L x y'_L` holds everywhere on its support. -/
noncomputable def semiRandomJointPMF (d r : ℕ) (ε : ℝ) :
    PMF ((LeafVec d (r + 1) × LeafVec d (r + 1)) × LeafVec d (r + 1)) :=
  (coupledLeavesPMF d ε r).bind fun ry ↦
    ((stepLeavesPMF d r ε ry.1).prod (coinFlipPMF d (r + 1) (markingParam ε))).map fun p ↦
      ((p.1, p.2), semiRandomNextLeaf ry.1 ry.2 p.1 p.2)
theorem map_fst_semiRandomJointPMF (d r : ℕ) (ε : ℝ) :
    (semiRandomJointPMF d r ε).map Prod.fst =
      (leafBroadcastCondPMF (Fin d) ε (r + 1) false).prod
        (coinFlipPMF d (r + 1) (markingParam ε)) := by
  rw [semiRandomJointPMF, PMF.map_bind]
  simp_rw [PMF.map_comp, show ∀ ry : LeafVec d r × LeafVec d r, Prod.fst ∘ (fun p ↦
      ((p.1, p.2), semiRandomNextLeaf ry.1 ry.2 p.1 p.2)) = id from fun _ ↦ rfl,
    PMF.map_id, pmf_prod_eq_bind_map (stepLeavesPMF d r ε _) _]
  rw [← PMF.bind_bind]
  change (((coupledLeavesPMF d ε r).bind (stepLeavesPMF d r ε ∘ Prod.fst)).bind fun y_L ↦
    (coinFlipPMF d (r + 1) (markingParam ε)).map (Prod.mk y_L)) = _
  rw [← PMF.bind_map, map_fst_coupledLeavesPMF, bind_stepLeavesPMF_leafBroadcastCondPMF,
    ← pmf_prod_eq_bind_map]
theorem map_snd_semiRandomJointPMF (d r : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (semiRandomJointPMF d r ε).map Prod.snd = leafBroadcastCondPMF (Fin d) ε (r + 1) true := by
  rw [semiRandomJointPMF, PMF.map_bind]
  have hcongr : ∀ ry ∈ (coupledLeavesPMF d ε r).support,
      ((((stepLeavesPMF d r ε ry.1).prod (coinFlipPMF d (r + 1) (markingParam ε))).map fun p ↦
        ((p.1, p.2), semiRandomNextLeaf ry.1 ry.2 p.1 p.2)).map Prod.snd) =
        stepLeavesPMF d r ε ry.2 := fun ry hry ↦ by
    rw [PMF.map_comp]; exact map_semiRandomNextLeaf_step hε (coupledLeavesPMF_fst_le_snd hry)
  rw [pmf_bind_congr_support _ hcongr]
  change (coupledLeavesPMF d ε r).bind (stepLeavesPMF d r ε ∘ Prod.snd) = _
  rw [← PMF.bind_map, map_snd_coupledLeavesPMF d hε r, bind_stepLeavesPMF_leafBroadcastCondPMF]
/-- Disintegrated exact `markingParam ε`-semirandom adversary at depth `r + 1`. -/
noncomputable def semiRandomAdversaryExact (d r : ℕ) (ε : ℝ)
    (σ_L x : LeafVec d (r + 1)) : PMF (LeafVec d (r + 1)) :=
  condKernelOfJoint (semiRandomJointPMF d r ε) (fun p ↦ p.1) (σ_L, x)
theorem isSemirandomAdversary_semiRandomAdversaryExact (d r : ℕ) (ε : ℝ) :
    IsSemirandomAdversary (semiRandomAdversaryExact d r ε) := by
  rw [isSemirandomAdversary_iff]; intro σ_L x σ_L' hmem
  rcases mem_support_condKernelOfJoint (semiRandomJointPMF d r ε) (fun p ↦ p.1) hmem with
    hsupp | ⟨_, hσ⟩
  · rw [semiRandomJointPMF, PMF.support_bind] at hsupp
    rcases Set.mem_iUnion₂.mp hsupp with ⟨ry, _, hp⟩
    rw [PMF.support_map] at hp; rcases hp with ⟨⟨a, b⟩, _, hEq⟩
    obtain ⟨h12, rfl⟩ := Prod.mk.inj hEq; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h12
    exact semiRandomNextLeaf_admissible ry.1 ry.2 a b
  · rw [hσ]; exact semirandomAdmissible_self σ_L x
/-- Exact zero-TV coupling identity for `semiRandomAdversaryExact` at `ρ = 2ε / (1 + ε)`. -/
theorem bind_semiRandomAdversaryExact (d r : ℕ) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ((leafBroadcastCondPMF (Fin d) ε (r + 1) false).prod (coinFlipPMF d (r + 1)
        (markingParam ε))).bind (fun p ↦ semiRandomAdversaryExact d r ε p.1 p.2) =
      leafBroadcastCondPMF (Fin d) ε (r + 1) true := by
  have h := bind_condKernelOfJoint (semiRandomJointPMF d r ε) (fun p ↦ p.1)
  rwa [map_fst_semiRandomJointPMF, map_snd_semiRandomJointPMF d r hε] at h
/-- **Exact semirandom information-theoretic lower bound:** for all `1 ≤ d` and `ε ∈ (0, 1)`, at
corruption rate `ρ = 2ε / (1 + ε)`, there exists a `ρ`-semirandom adversary achieving exact
equality (`probTvDist = 0 ≤ exp (-t)`) for all `t ≥ 1`. -/
theorem thm_semi_random_info_exact (d : ℕ) (_hd : 1 ≤ d) (ε : ℝ)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c_decay > 0, ∃ t_0 : ℕ, ∀ t ≥ t_0,
      ∃ A : LeafVec d t → LeafVec d t → PMF (LeafVec d t),
        IsSemirandomAdversary A ∧
        probTvDist (leafBroadcastCondMeasure (Fin d) ε t true)
          (((leafBroadcastCondPMF (Fin d) ε t false).prod
            (coinFlipPMF d t (2 * ε / (1 + ε)))).bind (fun p ↦ A p.1 p.2)).toMeasure ≤
          Real.exp (-(c_decay * (t : ℝ))) := by
  refine ⟨1, one_pos, 1, fun t ht ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  refine ⟨semiRandomAdversaryExact d r ε, isSemirandomAdversary_semiRandomAdversaryExact d r ε, ?_⟩
  rw [show (2 * ε / (1 + ε)) = markingParam ε from rfl,
    bind_semiRandomAdversaryExact d r ⟨hε.1.le, hε.2.le⟩, ← leafBroadcastCondMeasure_def,
    probTvDist_self]; exact (Real.exp_pos _).le
private lemma map_and_coinFlipBitPMF {ρ q : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ((coinFlipBitPMF ρ).prod (coinFlipBitPMF q)).map (fun ab ↦ ab.1 && ab.2) =
      coinFlipBitPMF (ρ * q) := by
  have hρq : ρ * q ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hρ.1 hq.1, (mul_le_of_le_one_left hq.1 hρ.2).trans hq.2⟩
  refine pmf_bool_prod_map_eq fun c ↦ ?_
  simp only [Fintype.sum_bool, PMF.prod_apply, ENNReal.toReal_mul, toReal_coinFlipBitPMF_true hρ,
    toReal_coinFlipBitPMF_true hq, toReal_coinFlipBitPMF_false hρ, toReal_coinFlipBitPMF_false hq]
  cases c
  · rw [toReal_coinFlipBitPMF_false hρq]; simp; ring
  · rw [toReal_coinFlipBitPMF_true hρq]; simp
private lemma map_and_coinFlipPMF (d t : ℕ) {ρ q : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    ((coinFlipPMF d t ρ).prod (coinFlipPMF d t q)).map (fun p v ↦ p.1 v && p.2 v) =
      coinFlipPMF d t (ρ * q) := by
  rw [coinFlipPMF_def, coinFlipPMF_def, coinFlipPMF_def,
    pmf_prod_pi_map (fun _ ↦ coinFlipBitPMF ρ) (fun _ ↦ coinFlipBitPMF q) (fun _ a b ↦ a && b)]
  simp_rw [map_and_coinFlipBitPMF hρ hq]
/-- Subsampled semirandom adversary thinning `Ber(4ε / (1 + 2ε))` coins independently with
probability `(1 + 2ε) / (2 * (1 + ε))` down to `Ber(2ε / (1 + ε))`. -/
noncomputable def semiRandomAdversarySubsample (d r : ℕ) (ε : ℝ)
    (σ_L x : LeafVec d (r + 1)) : PMF (LeafVec d (r + 1)) :=
  (coinFlipPMF d (r + 1) ((1 + 2 * ε) / (2 * (1 + ε)))).bind fun z ↦
    semiRandomAdversaryExact d r ε σ_L (fun v ↦ x v && z v)
theorem isSemirandomAdversary_semiRandomAdversarySubsample (d r : ℕ) (ε : ℝ) :
    IsSemirandomAdversary (semiRandomAdversarySubsample d r ε) := by
  rw [isSemirandomAdversary_iff]; intro σ_L x σ_L' hmem
  rw [semiRandomAdversarySubsample, PMF.support_bind] at hmem
  rcases Set.mem_iUnion₂.mp hmem with ⟨z, _, hz⟩
  have hadm := (isSemirandomAdversary_iff _).mp
    (isSemirandomAdversary_semiRandomAdversaryExact d r ε) σ_L (fun v ↦ x v && z v) σ_L' hz
  rw [semirandomAdmissible_iff] at hadm ⊢; exact fun v hv ↦ hadm v (by simp [hv])
/-- **Section 5 impossibility for `(4ε / (1 + 2ε))`-semirandom adversaries:** for all `1 ≤ d`
and `ε ∈ (0, 1 / 2]`, coin subsampling yields
exact TV distance `0 ≤ exp (-t)` for all `t ≥ 1`. -/
theorem thm_semi_random_info (d : ℕ) (_hd : 1 ≤ d) (ε : ℝ)
    (hε : ε ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    ∃ c_decay > 0, ∃ t_0 : ℕ, ∀ t ≥ t_0,
      ∃ A : LeafVec d t → LeafVec d t → PMF (LeafVec d t),
        IsSemirandomAdversary A ∧
        probTvDist (leafBroadcastCondMeasure (Fin d) ε t true)
          (((leafBroadcastCondPMF (Fin d) ε t false).prod
            (coinFlipPMF d t (4 * ε / (1 + 2 * ε)))).bind (fun p ↦ A p.1 p.2)).toMeasure ≤
          Real.exp (-(c_decay * (t : ℝ))) := by
  refine ⟨1, one_pos, 1, fun t ht ↦ ?_⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  refine ⟨semiRandomAdversarySubsample d r ε,
    isSemirandomAdversary_semiRandomAdversarySubsample d r ε, ?_⟩
  let ρ : ℝ := 4 * ε / (1 + 2 * ε); let q : ℝ := (1 + 2 * ε) / (2 * (1 + ε))
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hε.1]) (by linarith [hε.1]),
    (div_le_one (by linarith [hε.1])).mpr (by linarith [hε.2])⟩
  have hq : q ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith [hε.1]) (by linarith [hε.1]),
    (div_le_one (by linarith [hε.1])).mpr (by linarith)⟩
  have hprod_param : ρ * q = markingParam ε := by
    dsimp only [ρ, q]; rw [markingParam_def, div_mul_div_cancel₀ (by linarith [hε.1])]
    field_simp [show (1 + ε : ℝ) ≠ 0 by linarith [hε.1]]; ring
  have hbind : ((leafBroadcastCondPMF (Fin d) ε (r + 1) false).prod
        (coinFlipPMF d (r + 1) ρ)).bind
        (fun p ↦ semiRandomAdversarySubsample d r ε p.1 p.2) =
      ((leafBroadcastCondPMF (Fin d) ε (r + 1) false).prod
        (coinFlipPMF d (r + 1) (markingParam ε))).bind
        (fun p ↦ semiRandomAdversaryExact d r ε p.1 p.2) := by
    simpa [semiRandomAdversarySubsample, map_and_coinFlipPMF d (r + 1) hρ hq, hprod_param] using
      pmf_prod_bind_map_second (leafBroadcastCondPMF (Fin d) ε (r + 1) false)
        (coinFlipPMF d (r + 1) ρ) (coinFlipPMF d (r + 1) q)
        (fun a b v ↦ a v && b v) (semiRandomAdversaryExact d r ε)
  rw [show (4 * ε / (1 + 2 * ε)) = ρ from rfl, hbind,
    bind_semiRandomAdversaryExact d r ⟨hε.1.le, by linarith [hε.2]⟩,
    ← leafBroadcastCondMeasure_def, probTvDist_self]; exact (Real.exp_pos _).le
/-- Source-errata witness at `ε = 3 / 4 ∈ (0, 1)`: the Section 5 formula `4ε / (1 + 2ε)` gives
`6 / 5 > 1` (clamping `coinFlipBitPMF` to `PMF.pure true`), whereas `markingParam (3 / 4) = 6 / 7`
lies in `(0, 1)`. -/
theorem errata_semiRandom_threshold_exceeds_one :
    let ε : ℝ := 3 / 4
    ε ∈ Set.Ioo (0 : ℝ) 1 ∧ 4 * ε / (1 + 2 * ε) = 6 / 5 ∧ 1 < 4 * ε / (1 + 2 * ε) ∧
      coinFlipBitPMF (4 * ε / (1 + 2 * ε)) = PMF.pure true ∧
      markingParam ε = 6 / 7 ∧ markingParam ε ∈ Set.Ioo (0 : ℝ) 1 := by
  dsimp only; have hpmf : coinFlipBitPMF (4 * (3 / 4 : ℝ) / (1 + 2 * (3 / 4 : ℝ))) =
      PMF.pure true := by
    ext b; have hk : (edgeKeepProb (2 * (4 * (3 / 4 : ℝ) / (1 + 2 * (3 / 4 : ℝ))) - 1) : ℝ) = 1 :=
      by rw [edgeKeepProb_def, Set.coe_projIcc]; norm_num
    cases b <;> simp [hk, PMF.pure_apply]
  refine ⟨by norm_num, by norm_num, by norm_num, hpmf, by norm_num [markingParam_def],
    by norm_num [markingParam_def]⟩

end Papers.arxiv_2404_00768
