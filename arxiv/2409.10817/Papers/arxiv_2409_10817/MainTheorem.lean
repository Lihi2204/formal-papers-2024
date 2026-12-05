module

public import Papers.arxiv_2409_10817.ThreeComponentIdentities

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Main Theorem 1.1 (`mainthm`) and Joint Intended-Domain Non-Vacuity (`arXiv:2409.10817v1`, §1 & §3)

This module completes the proof of Theorem 1.1 (`mainthm`, `main.tex` lines 95–143) of Masato
Hoshino's *"A note on the Taylor estimates of iterated paraproducts"* (`arXiv:2409.10817v1`) and
verifies joint non-vacuity of its hypotheses on a non-degenerate Schwartz bump distribution:

* `norm_omegaThree_le`: **Theorem 1.1(2)** pointwise remainder estimate
  $\|\Omega^{\alpha, \beta, \gamma}(f, g, h)(y, x)\| \le C \|f\|_{B^\alpha_{\infty, \infty}}
  \|g\|_{B^\beta_{\infty, \infty}} \|h\|_{B^\gamma_{\infty, \infty}} \|y - x\|^{\alpha + \beta +
  \gamma}$.
* `omegaTwo_iSup_div_le`, `omegaThree_iSup_div_le`: supremum quotient bounds matching `main.tex`
  lines 113 and 140.
* `theorem1_1`: combined statement of **Theorem 1.1 (`mainthm`)** parts (1) and (2) for all
  $d \in \mathbb{N}$ (generalizing $d \ge 1$).
* `theorem1_1_intended_domain_nonvacuous`: joint non-vacuity witness showing that the
  hypotheses of Theorem 1.1 are jointly satisfied by `(canonicalLPChi 1, canonicalLPRho 1)`,
  $\alpha = \beta = \gamma = 5/4$, and a nonzero compactly supported smooth bump function
  $f_0 \in \mathcal{S}(\mathbb{R}^1, \mathbb{C})$ with strictly positive Besov norms.
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff ENNReal NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section Theorem11Part2AndCombined

variable {d : ℕ}

/-- Pointwise three-component Taylor remainder estimate: for
$\alpha, \beta, \gamma \in (0, \infty) \setminus \mathbb{N}$ with
$\alpha + \beta, \beta + \gamma, \alpha + \beta + \gamma \notin \mathbb{N}$,
`‖Ω^{α, β, γ}(f, g, h)(y, x)‖ ≤
  C ‖f‖_{B^α_{∞,∞}} ‖g‖_{B^β_{∞,∞}} ‖h‖_{B^γ_{∞,∞}} ‖y - x‖^{α + β + γ}`. -/
theorem norm_omegaThree_le {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n) (hγ_not : ∀ n : ℕ, γ ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) (hβγ_not : ∀ n : ℕ, β + γ ≠ n)
    (hαβγ_not : ∀ n : ℕ, α + β + γ ≠ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g h : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
        (hh : MemLPBesov χ ϱ γ ∞ ∞ h) (y x : CoordinateSpace d),
        ‖omegaThree hLP hα hβ hγ hf hg hh y x‖ ≤
          C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
            lpBesovNorm χ ϱ γ ∞ ∞ h * ‖y - x‖ ^ (α + β + γ) := by
  classical
  let termC : MultiIndex d → ℝ := fun k ↦
    if hk : k ∈ multiIndexLt d α then
      let hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
      have hRt : ∀ i ∈ Finset.Ico 0 3,
          (0 : ℝ) < tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
        rw [tripleSeq_def]; split_ifs <;> norm_num
      have hαt : ∀ i ∈ Finset.Ico 0 3,
          0 < tripleSeq (α - k.degree) (β + k.degree) γ i := fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hak
        · exact add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
        · exact hγ
      have hNI := isNonIntInterval_triple hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not k
      let hrem := norm_iteratedRemainder_le (d := d) 1 le_rfl (by decide : 0 < 3) le_rfl hRt hαt hNI
      let Cm := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose
      hrem.choose *
        ((bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ α) * Cm * (2 : ℝ) ^ γ)
    else 0
  have htermC0 (k : MultiIndex d) : 0 ≤ termC k := by
    dsimp only [termC]
    split_ifs with hk
    · let hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
      have hRt : ∀ i ∈ Finset.Ico 0 3,
          (0 : ℝ) < tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
        rw [tripleSeq_def]; split_ifs <;> norm_num
      have hαt : ∀ i ∈ Finset.Ico 0 3,
          0 < tripleSeq (α - k.degree) (β + k.degree) γ i := fun i hi ↦ by
        have := Finset.mem_Ico.1 hi
        rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · exact hak
        · exact add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
        · exact hγ
      have hNI := isNonIntInterval_triple hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not k
      let hrem := norm_iteratedRemainder_le (d := d) 1 le_rfl (by decide : 0 < 3) le_rfl hRt hαt hNI
      have hCm0 := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.1
      exact mul_nonneg hrem.choose_spec.1
        (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k)
          (by positivity)) (by positivity)) hCm0) (by positivity))
    · exact le_rfl
  have hRr : ∀ i ∈ Finset.Ico 0 2, (0 : ℝ) < pairSeq (8 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
    rw [pairSeq_def]; split_ifs <;> norm_num
  have hαr : ∀ i ∈ Finset.Ico 0 2, 0 < pairSeq (α + β) γ i := fun i hi ↦ by
    have := Finset.mem_Ico.1 hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact add_pos hα hβ; exact hγ]
  have hNIr := isNonIntInterval_pair_sum hγ_not hαβ_not hαβγ_not
  obtain ⟨Cr₀, hCr₀, hrem_r⟩ :=
    norm_iteratedRemainder_le (d := d) 1 le_rfl (by decide : 0 < 2) le_rfl hRr hαr hNIr
  obtain ⟨CR_seq, hCR_seq0, hrem_seq⟩ :=
    isDyadicBlockSeq_remainderBlockSeq hLP hα hβ hα_not hβ_not hαβ_not
  let remC : ℝ := Cr₀ * (CR_seq * (2 : ℝ) ^ γ)
  have hremC0 : 0 ≤ remC := mul_nonneg hCr₀ (mul_nonneg hCR_seq0 (by positivity))
  refine ⟨(∑ k ∈ multiIndexLt d α, termC k) + remC,
    add_nonneg (Finset.sum_nonneg fun k _ ↦ htermC0 k) hremC0, fun {f g h} hf hg hh y x ↦ ?_⟩
  let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
  let hSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hh).choose
  let gRep := besovRep hLP hβ hg
  let rSeq := remainderBlockSeq hLP hα hf hg hβ
  let F3 (k : MultiIndex d) :=
    tripleSeq (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) hSeq
  let α3 (k : MultiIndex d) := tripleSeq (α - k.degree) (β + k.degree) γ
  let F2 := pairSeq rSeq hSeq
  let α2 := pairSeq (α + β) γ
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hhSeq := isDyadicBlockSeq_lpSmoothSeq hLP hh (memLPBesov_iff.1 hh).choose_spec.1
  have hterm_bd (k : MultiIndex d) (hk : k ∈ multiIndexLt d α) :
      ‖iteratedRemainder 1 (F3 k) (α3 k) 0 3 y x‖ ≤
        termC k * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
          lpBesovNorm χ ϱ γ ∞ ∞ h * ‖y - x‖ ^ (α + β + γ) := by
    dsimp only [termC]
    rw [dite_eq_left hk]
    let hak : 0 < α - k.degree := sub_pos.2 (mem_multiIndexLt_iff.1 hk)
    have hRt : ∀ i ∈ Finset.Ico 0 3,
        (0 : ℝ) < tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i := fun i _ ↦ by
      rw [tripleSeq_def]; split_ifs <;> norm_num
    have hαt : ∀ i ∈ Finset.Ico 0 3,
        0 < tripleSeq (α - k.degree) (β + k.degree) γ i := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hak
      · exact add_pos_of_pos_of_nonneg hβ (Nat.cast_nonneg _)
      · exact hγ
    have hNI := isNonIntInterval_triple hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not k
    let hrem := norm_iteratedRemainder_le (d := d) 1 le_rfl (by decide : 0 < 3) le_rfl hRt hαt hNI
    have hpd := isDyadicBlockSeq_partialDerivSeq k hfSeq.1
    have hm_seq := (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.2 hg
    have hseq_t : ∀ i ∈ Finset.Ico 0 3,
        IsDyadicBlockSeq (tripleSeq (4 / 3 : ℝ) (4 / 3 : ℝ) (4 / 3 : ℝ) i) (α3 k i) ∞ ∞
          (F3 k i) := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · exact hpd.1
      · exact hm_seq.1
      · exact hhSeq.1
    have hsum : alphaSum (α3 k) 0 3 = α + β + γ := by
      rw [alphaSum_def, show Finset.Ico 0 3 = {0, 1, 2} from rfl,
        Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      simp only [α3, tripleSeq_zero, tripleSeq_one, tripleSeq_two]
      ring
    have hprod : ∏ i ∈ Finset.Ico 0 3, dyadicNorm (α3 k i) ∞ ∞ (F3 k i) =
        dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq) *
          dyadicNorm (β + k.degree) ∞ ∞ (momentBlockSeq hLP k gRep) *
          dyadicNorm γ ∞ ∞ hSeq := by
      rw [show Finset.Ico 0 3 = {0, 1, 2} from rfl,
        Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
      simp only [F3, α3, tripleSeq_zero, tripleSeq_one, tripleSeq_two]
      ring
    have hstep := (hrem.choose_spec.2 hseq_t y x).trans_eq
      (congrArg (fun e ↦ (hrem.choose * ∏ i ∈ Finset.Ico 0 3, dyadicNorm (α3 k i) ∞ ∞ (F3 k i)) *
        ‖y - x‖ ^ e) hsum)
    refine hstep.trans ?_
    rw [hprod]
    have h0_bd : dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq) ≤
        bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ α *
          lpBesovNorm χ ϱ α ∞ ∞ f :=
      hpd.2.trans ((mul_le_mul_of_nonneg_left hfSeq.2
        (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))).trans_eq (by ring))
    have h1_bd : dyadicNorm (β + k.degree) ∞ ∞ (momentBlockSeq hLP k gRep) ≤
        (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose * lpBesovNorm χ ϱ β ∞ ∞ g :=
      hm_seq.2
    have h2_bd : dyadicNorm γ ∞ ∞ hSeq ≤ (2 : ℝ) ^ γ * lpBesovNorm χ ϱ γ ∞ ∞ h := hhSeq.2
    have hmul_bd := mul_le_mul (mul_le_mul h0_bd h1_bd (dyadicNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))
        (by positivity)) (lpBesovNorm_nonneg _ _ _ _ _ f))) h2_bd (dyadicNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))
        (by positivity)) (lpBesovNorm_nonneg _ _ _ _ _ f))
        (mul_nonneg (isDyadicBlockSeq_momentBlockSeq hLP hβ k).choose_spec.1
          (lpBesovNorm_nonneg _ _ _ _ _ g)))
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul_bd hrem.choose_spec.1) (by positivity)).trans_eq ?_
    ring
  have hrem_bd :
      ‖iteratedRemainder 1 F2 α2 0 2 y x‖ ≤
        remC * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
          lpBesovNorm χ ϱ γ ∞ ∞ h * ‖y - x‖ ^ (α + β + γ) := by
    have hr_seq := hrem_seq hf hg
    have hseq_r : ∀ i ∈ Finset.Ico 0 2,
        IsDyadicBlockSeq (pairSeq (8 / 3 : ℝ) (4 / 3 : ℝ) i) (α2 i) ∞ ∞ (F2 i) := fun i hi ↦ by
      have := Finset.mem_Ico.1 hi
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> [exact hr_seq.1; exact hhSeq.1]
    have hsum : alphaSum α2 0 2 = α + β + γ := by
      rw [alphaSum_def, show Finset.Ico 0 2 = {0, 1} from rfl, Finset.sum_pair (by decide)]
      simp only [α2, pairSeq_zero, pairSeq_one]
    have hprod : ∏ i ∈ Finset.Ico 0 2, dyadicNorm (α2 i) ∞ ∞ (F2 i) =
        dyadicNorm (α + β) ∞ ∞ rSeq * dyadicNorm γ ∞ ∞ hSeq := by
      rw [show Finset.Ico 0 2 = {0, 1} from rfl, Finset.prod_pair (by decide)]
      simp only [F2, α2, pairSeq_zero, pairSeq_one]
    refine (hrem_r hseq_r y x).trans ?_
    rw [hsum, hprod]
    have hmul_bd := mul_le_mul hr_seq.2 hhSeq.2 (dyadicNorm_nonneg _ _ _ _)
      (mul_nonneg (mul_nonneg hCR_seq0 (lpBesovNorm_nonneg _ _ _ _ _ f))
        (lpBesovNorm_nonneg _ _ _ _ _ g))
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmul_bd hCr₀) (by positivity)).trans_eq ?_
    dsimp only [remC]; ring
  rw [omegaThree_eq_sum_iteratedRemainder hLP hα hβ hγ hα_not hβ_not hαβ_not hf hg hh y x]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k hk ↦ hterm_bd k hk)) hrem_bd).trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

/-- Supremum quotient bound for $\Omega^{\alpha, \beta}(f, g)(y, x) / |y - x|^{\alpha + \beta}$. -/
theorem omegaTwo_iSup_div_le {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g),
        (∀ x y : CoordinateSpace d,
          ‖omegaTwo hLP hα hβ hf hg y x‖ / ‖y - x‖ ^ (α + β) ≤
            C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g) ∧
        (⨆ (x : CoordinateSpace d) (y : CoordinateSpace d),
          ‖omegaTwo hLP hα hβ hf hg y x‖ / ‖y - x‖ ^ (α + β)) ≤
          C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g := by
  obtain ⟨C, hC0, hpt⟩ := norm_omegaTwo_le hLP hα hβ hα_not hβ_not hαβ_not
  refine ⟨C, hC0, fun {f g} hf hg ↦ ?_⟩
  have hB : 0 ≤ C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g :=
    mul_nonneg (mul_nonneg hC0 (lpBesovNorm_nonneg _ _ _ _ _ f)) (lpBesovNorm_nonneg _ _ _ _ _ g)
  have hdiv (x y : CoordinateSpace d) :
      ‖omegaTwo hLP hα hβ hf hg y x‖ / ‖y - x‖ ^ (α + β) ≤
        C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g := by
    rcases eq_or_lt_of_le (norm_nonneg (y - x)) with hr0 | hr_pos
    · rw [← hr0, Real.zero_rpow (by positivity), div_zero]
      exact hB
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)).2 (hpt hf hg y x)
  refine ⟨hdiv, ?_⟩
  have hbdd_x : ∀ x : CoordinateSpace d,
      BddAbove (Set.range fun y : CoordinateSpace d ↦
        ‖omegaTwo hLP hα hβ hf hg y x‖ / ‖y - x‖ ^ (α + β)) := fun x ↦
    ⟨_, Set.forall_mem_range.2 fun y ↦ hdiv x y⟩
  have hsup_x (x : CoordinateSpace d) :
      (⨆ y : CoordinateSpace d, ‖omegaTwo hLP hα hβ hf hg y x‖ / ‖y - x‖ ^ (α + β)) ≤
        C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g :=
    ciSup_le fun y ↦ hdiv x y
  rcases isEmpty_or_nonempty (CoordinateSpace d) with hempty | hne
  · simp [hB]
  · exact ciSup_le hsup_x

/-- Supremum quotient bound for $\Omega^{\alpha, \beta, \gamma}(f, g, h)(y, x) /
|y - x|^{\alpha + \beta + \gamma}$. -/
theorem omegaThree_iSup_div_le {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n) (hγ_not : ∀ n : ℕ, γ ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) (hβγ_not : ∀ n : ℕ, β + γ ≠ n)
    (hαβγ_not : ∀ n : ℕ, α + β + γ ≠ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g h : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
        (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
        (∀ x y : CoordinateSpace d,
          ‖omegaThree hLP hα hβ hγ hf hg hh y x‖ / ‖y - x‖ ^ (α + β + γ) ≤
            C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              lpBesovNorm χ ϱ γ ∞ ∞ h) ∧
        (⨆ (x : CoordinateSpace d) (y : CoordinateSpace d),
          ‖omegaThree hLP hα hβ hγ hf hg hh y x‖ / ‖y - x‖ ^ (α + β + γ)) ≤
          C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
            lpBesovNorm χ ϱ γ ∞ ∞ h := by
  obtain ⟨C, hC0, hpt⟩ :=
    norm_omegaThree_le hLP hα hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not
  refine ⟨C, hC0, fun {f g h} hf hg hh ↦ ?_⟩
  have hB : 0 ≤ C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
      lpBesovNorm χ ϱ γ ∞ ∞ h :=
    mul_nonneg (mul_nonneg (mul_nonneg hC0 (lpBesovNorm_nonneg _ _ _ _ _ f))
      (lpBesovNorm_nonneg _ _ _ _ _ g)) (lpBesovNorm_nonneg _ _ _ _ _ h)
  have hdiv (x y : CoordinateSpace d) :
      ‖omegaThree hLP hα hβ hγ hf hg hh y x‖ / ‖y - x‖ ^ (α + β + γ) ≤
        C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
          lpBesovNorm χ ϱ γ ∞ ∞ h := by
    rcases eq_or_lt_of_le (norm_nonneg (y - x)) with hr0 | hr_pos
    · rw [← hr0, Real.zero_rpow (by positivity), div_zero]
      exact hB
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos hr_pos _)).2 (hpt hf hg hh y x)
  refine ⟨hdiv, ?_⟩
  have hsup_x (x : CoordinateSpace d) :
      (⨆ y : CoordinateSpace d, ‖omegaThree hLP hα hβ hγ hf hg hh y x‖ / ‖y - x‖ ^ (α + β + γ)) ≤
        C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
          lpBesovNorm χ ϱ γ ∞ ∞ h :=
    ciSup_le fun y ↦ hdiv x y
  rcases isEmpty_or_nonempty (CoordinateSpace d) with hempty | hne
  · simp [hB]
  · exact ciSup_le hsup_x

/-- Combined Taylor estimates for two- and three-component Bony paraproducts: for any
Littlewood–Paley partition `(χ, ϱ)` on `CoordinateSpace d` and
$\alpha, \beta, \gamma \in (0, \infty) \setminus \mathbb{N}$ with
$\alpha + \beta, \beta + \gamma, \alpha + \beta + \gamma \notin \mathbb{N}$:
1. $D^k(f, g)$ (`|k| < \alpha + \beta`) is a bounded continuous function representing
   $\partial^k(f \prec g) - \sum_{k_1 + k_2 = k, |k_1| < \alpha, |k_2| \ge \beta}
   \binom{k}{k_1} \partial^{k_1} f \, \partial^{k_2} g$, and
   $\sup_{x, y} |\Omega^{\alpha, \beta}(f, g)(y, x)| / |y - x|^{\alpha + \beta} \lesssim
   \|f\|_{B^\alpha_{\infty, \infty}} \|g\|_{B^\beta_{\infty, \infty}}$;
2. $D^k(f, g, h)$ (`|k| < \alpha + \beta + \gamma`) is bounded continuous,
   $g \prec_0 h = g \prec h$, $g \prec_\ell h \in B^{\beta + \gamma + |\ell|}_{\infty, \infty}$ for
   $\ell \neq 0$, and
   $\sup_{x, y} |\Omega^{\alpha, \beta, \gamma}(f, g, h)(y, x)| /
   |y - x|^{\alpha + \beta + \gamma} \lesssim
   \|f\|_{B^\alpha_{\infty, \infty}} \|g\|_{B^\beta_{\infty, \infty}}
   \|h\|_{B^\gamma_{\infty, \infty}}$. -/
theorem theorem1_1 {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n) (hγ_not : ∀ n : ℕ, γ ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) (hβγ_not : ∀ n : ℕ, β + γ ≠ n)
    (hαβγ_not : ∀ n : ℕ, α + β + γ ≠ n) :
    (∀ {k : MultiIndex d}, (k.degree : ℝ) < α + β →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)}
          (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g),
          Continuous (DTwoFunc hLP hf hg k) ∧
            (∀ x : CoordinateSpace d,
              ‖DTwoFunc hLP hf hg k x‖ ≤
                C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g) ∧
            ∀ hmem : MemLp (DTwoFunc hLP hf hg k) ∞ volume,
              (hmem.toLp (DTwoFunc hLP hf hg k) : 𝓢'(CoordinateSpace d, ℂ)) =
                partialDerivDistr k (bonyParaproduct χ ϱ f g) -
                  ∑ k₁ ∈ (MultiIndex.iicFinset k).filter
                      (fun k₁ ↦ (k₁.degree : ℝ) < α ∧ β ≤ ((k - k₁).degree : ℝ)),
                    (MultiIndex.choose k k₁ : ℂ) •
                      bonyMul χ ϱ (partialDerivDistr k₁ f) (partialDerivDistr (k - k₁) g)) ∧
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧
      ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g),
        (∀ y x : CoordinateSpace d,
          ‖omegaTwo hLP hα hβ hf hg y x‖ ≤
            C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g * ‖y - x‖ ^ (α + β)) ∧
        (⨆ (x : CoordinateSpace d) (y : CoordinateSpace d),
          ‖omegaTwo hLP hα hβ hf hg y x‖ / ‖y - x‖ ^ (α + β)) ≤
          C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g) ∧
    (∀ {k : MultiIndex d}, (k.degree : ℝ) < α + β + γ →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {f g h : 𝓢'(CoordinateSpace d, ℂ)}
          (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
          (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
          Continuous (DThreeFunc hLP hα hβ hf hg hh k) ∧
            ∀ x : CoordinateSpace d,
              ‖DThreeFunc hLP hα hβ hf hg hh k x‖ ≤
                C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                  lpBesovNorm χ ϱ γ ∞ ∞ h) ∧
    (∀ {g h : 𝓢'(CoordinateSpace d, ℂ)}
      (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
      momentParaproduct hLP hβ hγ 0 hg hh = bonyParaproduct χ ϱ g h) ∧
    (∀ {ℓ : MultiIndex d}, ℓ ≠ 0 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ {g h : 𝓢'(CoordinateSpace d, ℂ)}
          (hg : MemLPBesov χ ϱ β ∞ ∞ g) (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
          MemLPBesov χ ϱ (β + γ + ℓ.degree) ∞ ∞ (momentParaproduct hLP hβ hγ ℓ hg hh) ∧
            lpBesovNorm χ ϱ (β + γ + ℓ.degree) ∞ ∞ (momentParaproduct hLP hβ hγ ℓ hg hh) ≤
              C * lpBesovNorm χ ϱ β ∞ ∞ g * lpBesovNorm χ ϱ γ ∞ ∞ h) ∧
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ {f g h : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
        (hh : MemLPBesov χ ϱ γ ∞ ∞ h),
        (∀ y x : CoordinateSpace d,
          ‖omegaThree hLP hα hβ hγ hf hg hh y x‖ ≤
            C₂ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              lpBesovNorm χ ϱ γ ∞ ∞ h * ‖y - x‖ ^ (α + β + γ)) ∧
        (⨆ (x : CoordinateSpace d) (y : CoordinateSpace d),
          ‖omegaThree hLP hα hβ hγ hf hg hh y x‖ / ‖y - x‖ ^ (α + β + γ)) ≤
          C₂ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
            lpBesovNorm χ ϱ γ ∞ ∞ h) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨C, hC0, hD⟩ := DTwoFunc_continuous_and_bound hLP hα hβ hα_not hβ_not hαβ_not hk
    refine ⟨C, hC0, fun {f g} hf hg ↦ ?_⟩
    exact ⟨(hD hf hg).1, (hD hf hg).2,
      fun hmem ↦ DTwoFunc_toDistr_eq hLP hα hβ hα_not hβ_not hαβ_not hf hg hk hmem⟩
  · obtain ⟨C₁, hC₁, hpt⟩ := norm_omegaTwo_le hLP hα hβ hα_not hβ_not hαβ_not
    obtain ⟨C₁', hC₁', hsup⟩ := omegaTwo_iSup_div_le hLP hα hβ hα_not hβ_not hαβ_not
    refine ⟨max C₁ C₁', le_max_of_le_left hC₁, fun {f g} hf hg ↦ ?_⟩
    have hnf := lpBesovNorm_nonneg χ ϱ α ∞ ∞ f
    have hng := lpBesovNorm_nonneg χ ϱ β ∞ ∞ g
    refine ⟨fun y x ↦ (hpt hf hg y x).trans ?_, (hsup hf hg).2.trans ?_⟩
    · have hle : C₁ ≤ max C₁ C₁' := le_max_left _ _
      gcongr
    · have hle : C₁' ≤ max C₁ C₁' := le_max_right _ _
      gcongr
  · intro k hk
    exact DThreeFunc_continuous_and_bound hLP hα hβ hγ hα_not hβ_not hγ_not
      hαβ_not hβγ_not hαβγ_not hk
  · intro g h hg hh
    exact momentParaproduct_zero hLP hβ hγ hg hh
  · intro ℓ hℓ
    exact momentParaproduct_memLPBesov hLP hβ hγ hℓ
  · obtain ⟨C₂, hC₂, hpt⟩ :=
      norm_omegaThree_le hLP hα hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not
    obtain ⟨C₂', hC₂', hsup⟩ :=
      omegaThree_iSup_div_le hLP hα hβ hγ hα_not hβ_not hγ_not hαβ_not hβγ_not hαβγ_not
    refine ⟨max C₂ C₂', le_max_of_le_left hC₂, fun {f g h} hf hg hh ↦ ?_⟩
    have hnf := lpBesovNorm_nonneg χ ϱ α ∞ ∞ f
    have hng := lpBesovNorm_nonneg χ ϱ β ∞ ∞ g
    have hnh := lpBesovNorm_nonneg χ ϱ γ ∞ ∞ h
    refine ⟨fun y x ↦ (hpt hf hg hh y x).trans ?_, (hsup hf hg hh).2.trans ?_⟩
    · have hle : C₂ ≤ max C₂ C₂' := le_max_left _ _
      gcongr
    · have hle : C₂' ≤ max C₂ C₂' := le_max_right _ _
      gcongr

end Theorem11Part2AndCombined

section IntendedDomainNonVacuity

private theorem lpBesovNorm_pos_of_ne_zero {d : ℕ} {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {u : 𝓢'(CoordinateSpace d, ℂ)} (hu : MemLPBesov χ ϱ α p q u) (hu_ne : u ≠ 0) :
    0 < lpBesovNorm χ ϱ α p q u := by
  refine lt_of_le_of_ne (lpBesovNorm_nonneg χ ϱ α p q u) (fun h0 ↦ hu_ne ?_)
  obtain ⟨f, hf, _⟩ := memLPBesov_iff.1 hu
  refine eq_of_forall_lpBlock_eq hLP fun n ↦ ?_
  rw [map_zero, hf n]
  have hle := rpow_mul_norm_lpBlock_le hu hf n
  rw [← h0] at hle
  have hfn0 : ‖f n‖ ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (by positivity)
  have hfn_eq : f n = 0 := norm_le_zero_iff.1 hfn0
  rw [hfn_eq, Lp.toTemperedDistribution_zero]

private noncomputable def bump1 : ContDiffBump (0 : CoordinateSpace 1) where
  rIn := 1
  rOut := 2
  rIn_pos := zero_lt_one
  rIn_lt_rOut := one_lt_two

private noncomputable def schwartzBump1 : 𝓢(CoordinateSpace 1, ℂ) :=
  (bump1.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump1.contDiff)

private lemma schwartzBump1_apply (x : CoordinateSpace 1) :
    (schwartzBump1 : CoordinateSpace 1 → ℂ) x = (bump1 x : ℂ) :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

private lemma schwartzBump1_distr_ne_zero :
    (schwartzBump1 : 𝓢'(CoordinateSpace 1, ℂ)) ≠ 0 := by
  intro hzero
  have hmem_b : MemLp (fun x : CoordinateSpace 1 ↦ (bump1 x : ℂ)) ∞ volume :=
    memLp_top_of_bound (Complex.ofRealCLM.continuous.comp bump1.continuous).aestronglyMeasurable 1
      (.of_forall fun x ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (bump1.nonneg' x)]
        exact bump1.le_one)
  have hf₀_lp : (schwartzBump1 : 𝓢'(CoordinateSpace 1, ℂ)) =
      (hmem_b.toLp (fun x : CoordinateSpace 1 ↦ (bump1 x : ℂ)) : 𝓢'(CoordinateSpace 1, ℂ)) :=
    (Lp.toTemperedDistribution_toLp_eq (p := ∞) (μ := volume) schwartzBump1).symm.trans
      (congrArg Lp.toTemperedDistribution
        ((bump1.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap_toLp
          (Complex.ofRealCLM.contDiff.comp bump1.contDiff) hmem_b))
  have hval : ((schwartzBump1 : 𝓢'(CoordinateSpace 1, ℂ))) schwartzBump1 = 0 := by
    rw [hzero]; rfl
  rw [hf₀_lp, Lp.toTemperedDistribution_apply] at hval
  have hint_f : ∫ x : CoordinateSpace 1, schwartzBump1 x • schwartzBump1 x ∂volume = 0 := by
    have hae : (fun x : CoordinateSpace 1 ↦ schwartzBump1 x • schwartzBump1 x) =ᵐ[volume]
        fun x ↦ schwartzBump1 x • (hmem_b.toLp (fun y : CoordinateSpace 1 ↦ (bump1 y : ℂ)) :
          CoordinateSpace 1 → ℂ) x := by
      filter_upwards [hmem_b.coeFn_toLp] with x hx
      rw [hx, schwartzBump1_apply x]
    exact (integral_congr_ae hae).trans hval
  have hint0 :
      ∫ x : CoordinateSpace 1, ‖(schwartzBump1 : CoordinateSpace 1 → ℂ) x‖ ^ 2 ∂volume = 0 := by
    have hcongr : (fun x : CoordinateSpace 1 ↦ ‖(schwartzBump1 : CoordinateSpace 1 → ℂ) x‖ ^ 2) =
        fun x ↦ Complex.reCLM (schwartzBump1 x • schwartzBump1 x) := by
      ext x
      rw [schwartzBump1_apply x, smul_eq_mul, Complex.norm_real,
        Real.norm_of_nonneg (bump1.nonneg' x), ← Complex.ofReal_mul, Complex.reCLM_apply,
        Complex.ofReal_re, sq]
    have hint_sq := schwartzBump1.integrable_norm_pow_mul_norm_sq (μ := volume) 0
    have hint_prod :
        Integrable (fun x : CoordinateSpace 1 ↦ schwartzBump1 x • schwartzBump1 x) volume :=
      (integrable_norm_iff (by fun_prop)).1 (by
        simpa only [pow_zero, one_mul, norm_smul, sq] using hint_sq)
    rw [hcongr, Complex.reCLM.integral_comp_comm hint_prod, hint_f, map_zero]
  have hf₀_fun_zero : schwartzBump1 = 0 :=
    (schwartzBump1.integral_norm_sq_eq_zero_iff (μ := volume)).1 hint0
  have h0_eq : (schwartzBump1 : CoordinateSpace 1 → ℂ) 0 = 0 := by
    rw [hf₀_fun_zero]; rfl
  rw [schwartzBump1_apply, bump1.one_of_mem_closedBall (mem_closedBall_self zero_le_one),
    Complex.ofReal_one] at h0_eq
  exact one_ne_zero h0_eq

/-- Joint intended-domain non-vacuity witness: in $d = 1$ with the canonical partition
`(canonicalLPChi 1, canonicalLPRho 1)` and exponents
$\alpha = \beta = \gamma = 5/4 \in (1, \infty) \setminus \mathbb{N}$, a compactly supported smooth
bump function yields a nonzero tempered distribution in
$B^{5/4}_{\infty, \infty}(\mathbb{R}^1, \mathbb{C})$ with strictly positive Besov norm satisfying
all hypotheses of `theorem1_1` simultaneously. -/
theorem theorem1_1_intended_domain_nonvacuous :
    ∃ (χ ϱ : CoordinateSpace 1 → ℝ) (α β γ : ℝ) (f : 𝓢'(CoordinateSpace 1, ℂ)),
      IsLPPartition 1 χ ϱ ∧ 0 < α ∧ 0 < β ∧ 0 < γ ∧
        (∀ n : ℕ, α ≠ n) ∧ (∀ n : ℕ, β ≠ n) ∧ (∀ n : ℕ, γ ≠ n) ∧
        (∀ n : ℕ, α + β ≠ n) ∧ (∀ n : ℕ, β + γ ≠ n) ∧ (∀ n : ℕ, α + β + γ ≠ n) ∧
        f ≠ 0 ∧ MemLPBesov χ ϱ α ∞ ∞ f ∧ MemLPBesov χ ϱ β ∞ ∞ f ∧ MemLPBesov χ ϱ γ ∞ ∞ f ∧
        0 < lpBesovNorm χ ϱ α ∞ ∞ f ∧
        0 < lpBesovNorm χ ϱ β ∞ ∞ f ∧
        0 < lpBesovNorm χ ϱ γ ∞ ∞ f := by
  have hmem : MemLPBesov (canonicalLPChi 1) (canonicalLPRho 1) (5 / 4 : ℝ) ∞ ∞
      (schwartzBump1 : 𝓢'(CoordinateSpace 1, ℂ)) :=
    (memLPBesov_iff_memBesov (isLPPartition_canonical 1) bump1 (5 / 4 : ℝ) ∞ ∞
      (schwartzBump1 : 𝓢'(CoordinateSpace 1, ℂ))).2
      (schwartzBump1.memBesov bump1 (5 / 4 : ℝ) ∞ ENNReal.top_ne_zero)
  have hpos : 0 < lpBesovNorm (canonicalLPChi 1) (canonicalLPRho 1) (5 / 4 : ℝ) ∞ ∞
      (schwartzBump1 : 𝓢'(CoordinateSpace 1, ℂ)) :=
    lpBesovNorm_pos_of_ne_zero (isLPPartition_canonical 1) hmem schwartzBump1_distr_ne_zero
  have hnot_eq : ∀ (k : ℕ) (hk : 4 * (k : ℝ) = 5), False := by
    intro k hk
    have h4k : 4 * k = 5 := by exact_mod_cast hk
    omega
  have hnot_eq2 : ∀ (k : ℕ) (hk : 2 * (k : ℝ) = 5), False := by
    intro k hk
    have h2k : 2 * k = 5 := by exact_mod_cast hk
    omega
  have hnot_eq4 : ∀ (k : ℕ) (hk : 4 * (k : ℝ) = 15), False := by
    intro k hk
    have h4k : 4 * k = 15 := by exact_mod_cast hk
    omega
  exact ⟨canonicalLPChi 1, canonicalLPRho 1, 5 / 4, 5 / 4, 5 / 4,
    (schwartzBump1 : 𝓢'(CoordinateSpace 1, ℂ)),
    isLPPartition_canonical 1, by norm_num, by norm_num, by norm_num,
    fun n heq ↦ hnot_eq n (by linarith),
    fun n heq ↦ hnot_eq n (by linarith),
    fun n heq ↦ hnot_eq n (by linarith),
    fun n heq ↦ hnot_eq2 n (by linarith),
    fun n heq ↦ hnot_eq2 n (by linarith),
    fun n heq ↦ hnot_eq4 n (by linarith),
    schwartzBump1_distr_ne_zero, hmem, hmem, hmem, hpos, hpos, hpos⟩

end IntendedDomainNonVacuity

end Papers.arxiv_2409_10817
