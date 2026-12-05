module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14791.Basic
public import Papers.arxiv_2412_14791.Tractability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Papers.arxiv_2412_14791.LatticeCount

/-!
# Average-Case Algebraic Tractability for Periodic Gevrey Kernels

Specializes the abstract average-case complexity criteria to the periodic Gevrey eigenvalue
sequence, establishes sharp two-sided bounds on the trace `Λ_d` and half-power trace
`∑_k λ_{d,k}^{1/2}` across all parameter regimes `α, β, p > 0`, and proves the complete
characterization of algebraic tractability and the curse of dimensionality for `spectralAvgErr`.

## Main declarations

- `infoComplexity_spectralAvgErr_nor_le_abs`: normalized vs. absolute complexity comparison
- `lemma_3_2_spectral`, `lemma_3_3_spectral`: Gevrey specializations of the upper and lower
  average-case complexity lemmas
- `one_lt_tsum_int_exp_neg_rpow`, `gevreyHalfTrace_le_pow_of_le`,
  `exists_const_gevreyHalfTrace_le_exp_d_log`, `exists_const_gevreyHalfTrace_le_exp_log_rpow`,
  `pow_le_gevreyTrace_of_le`, `exists_super_qpt_gevreyTrace_of_lt`: trace and half-trace estimates
- `isAlgWeaklyTractableST_spectralAvgErr_of_one_lt_t`, `isAlgUWT_spectralAvgErr_iff`,
  `isAlgWT_spectralAvgErr_iff`, `isAlgWeaklyTractableST_spectralAvgErr_iff_of_t_le_one`,
  `not_isAlgQPT_spectralAvgErr`, `not_isAlgPT_spectralAvgErr`, `not_isAlgSPT_spectralAvgErr`,
  `suffersCurseOfDim_spectralAvgErr_iff`: complete algebraic tractability characterization

## Source correspondence

Section 2 Theorem 2.2 and Section 3 Lemmas 3.2, 3.3, and Proof of Theorem 2.2 in
`main.tex` (`arXiv:2412.14791`).
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_2412_14791

/-! ### Private summability, factorization, and shell-decomposition helpers -/

private lemma summable_exp_neg_mul_abs_rpow_int {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    Summable fun h : ℤ ↦ Real.exp (-c * (|(h : ℝ)|) ^ p) := by
  have h1 := summable_exp_neg_mul_lpNorm_rpow (d := 1) hp hc hp
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  refine (h1.comp_injective e.injective).congr fun h ↦ ?_
  dsimp [Function.comp_def]
  rw [lpNorm_rpow_p hp, lpPowSum_def, Fin.sum_univ_one]
  rfl

private lemma summable_exp_neg_mul_nat_rpow' {c γ : ℝ} (hc : 0 < c) (hγ : 0 < γ) :
    Summable fun m : ℕ ↦ Real.exp (-c * (m : ℝ) ^ γ) := by
  have h1 := summable_exp_neg_mul_abs_rpow_int hc hγ
  refine (h1.comp_injective Int.ofNat_injective).congr fun m ↦ ?_
  simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)]

private lemma summable_and_tsum_prod_fin_int' {d : ℕ} {f : ℤ → ℝ}
    (hf0 : ∀ z, 0 ≤ f z) (hf : Summable f) :
    Summable (fun k : Fin d → ℤ ↦ ∏ i : Fin d, f (k i)) ∧
      (∑' k : Fin d → ℤ, ∏ i : Fin d, f (k i)) = (∑' z : ℤ, f z) ^ d := by
  induction d with
  | zero => exact ⟨Summable.of_finite, by simp⟩
  | succ d ih =>
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℤ) p.1 p.2
        invFun := fun k ↦ (k 0, Fin.tail k)
        left_inv := fun p ↦ by ext <;> simp [Fin.tail]
        right_inv := fun k ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.tail] }
    have hprod_sum : Summable fun p : ℤ × (Fin d → ℤ) ↦ f p.1 * ∏ i : Fin d, f (p.2 i) :=
      Summable.mul_of_nonneg hf ih.1 hf0 (fun k ↦ Finset.prod_nonneg fun i _ ↦ hf0 (k i))
    have hcongr : ∀ p : ℤ × (Fin d → ℤ),
        (∏ i : Fin (d + 1), f (e p i)) = f p.1 * ∏ i : Fin d, f (p.2 i) := by
      intro p
      change ∏ i : Fin (d + 1), f (Fin.cons (α := fun _ ↦ ℤ) p.1 p.2 i) =
        f p.1 * ∏ i : Fin d, f (p.2 i)
      rw [Fin.prod_univ_succ]; simp
    have hsum : Summable fun k : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), f (k i) := by
      rw [← e.summable_iff]; exact hprod_sum.congr fun p ↦ (hcongr p).symm
    refine ⟨hsum, ?_⟩
    rw [← e.tsum_eq]
    simp_rw [hcongr]
    rw [← Summable.tsum_mul_tsum hf ih.1 hprod_sum, ih.2, pow_succ']

/-- The 1D integer exponential series `∑_{h ∈ ℤ} exp (-c * |h|^p)` strictly exceeds `1`. -/
theorem one_lt_tsum_int_exp_neg_rpow {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    1 < ∑' h : ℤ, Real.exp (-c * (|(h : ℝ)|) ^ p) := by
  have hsum := summable_exp_neg_mul_abs_rpow_int hc hp
  have hpair : ∑ h ∈ ({(0 : ℤ), 1} : Finset ℤ), Real.exp (-c * (|(h : ℝ)|) ^ p) ≤
      ∑' h : ℤ, Real.exp (-c * (|(h : ℝ)|) ^ p) :=
    hsum.sum_le_tsum {(0 : ℤ), 1} fun _ _ ↦ (Real.exp_pos _).le
  have hval : ∑ h ∈ ({(0 : ℤ), 1} : Finset ℤ), Real.exp (-c * (|(h : ℝ)|) ^ p) =
      1 + Real.exp (-c) := by
    rw [Finset.sum_pair (by decide : (0 : ℤ) ≠ 1)]
    simp [Real.zero_rpow hp.ne', Real.one_rpow]
  linarith [Real.exp_pos (-c)]

private lemma gevreyHalfTrace_le_of_shell_sum_le {d : ℕ} {α β p B : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (hB : ∀ M : ℕ, ∑ m ∈ Finset.range M,
      Real.exp (-β * (m : ℝ) ^ (α / p)) * (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) ≤ B) :
    gevreyHalfTrace d α β p ≤ B := by
  classical
  rw [gevreyHalfTrace_def]
  apply le_of_tendsto (summable_gevreyHalfWeight (d := d) hα hβ hp).hasSum
  refine Filter.Eventually.of_forall fun F : Finset (Fin d → ℤ) ↦ ?_
  set M : ℕ := F.sup (fun k ↦ ⌊lpPowSum p k⌋₊) + 1
  have hmaps : ∀ k ∈ F, ⌊lpPowSum p k⌋₊ ∈ Finset.range M := fun k hk ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun k ↦ ⌊lpPowSum p k⌋₊) hk))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ m ∈ Finset.range M,
        ∑ k ∈ F.filter (fun k ↦ ⌊lpPowSum p k⌋₊ = m), Real.exp (-β * (lpNorm p k) ^ α)
      ≤ ∑ m ∈ Finset.range M,
          Real.exp (-β * (m : ℝ) ^ (α / p)) * (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) := by
        apply Finset.sum_le_sum; intro m _
        set S : Finset (Fin d → ℤ) := F.filter (fun k ↦ ⌊lpPowSum p k⌋₊ = m)
        have hterm : ∀ k ∈ S,
            Real.exp (-β * (lpNorm p k) ^ α) ≤ Real.exp (-β * (m : ℝ) ^ (α / p)) := by
          intro k hk
          have hm_le : (m : ℝ) ≤ lpPowSum p k :=
            (Finset.mem_filter.mp hk).2 ▸ Nat.floor_le (lpPowSum_nonneg p k)
          have hpow : (m : ℝ) ^ (α / p) ≤ (lpNorm p k) ^ α := by
            rw [lpNorm_rpow_eq_lpPowSum_rpow]
            exact Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le (div_pos hα hp).le
          exact Real.exp_le_exp.mpr (by nlinarith)
        have hcard : S.card ≤ lpLatticeCard d ((m + 1 : ℕ) : ℝ) p := by
          have hsub : (S : Set (Fin d → ℤ)) ⊆ lpLatticeBall d ((m + 1 : ℕ) : ℝ) p := by
            intro k hk
            have hm_eq : ⌊lpPowSum p k⌋₊ = m := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
            rw [mem_lpLatticeBall]
            have hlt : lpPowSum p k < ((m + 1 : ℕ) : ℝ) := by
              push_cast; rw [← hm_eq]; exact Nat.lt_floor_add_one (lpPowSum p k)
            exact hlt.le
          rw [← Set.ncard_coe_finset S, lpLatticeCard_def]
          exact Set.ncard_le_ncard hsub (lpLatticeBall_finite hp _)
        calc ∑ k ∈ S, Real.exp (-β * (lpNorm p k) ^ α)
            ≤ ∑ _k ∈ S, Real.exp (-β * (m : ℝ) ^ (α / p)) := Finset.sum_le_sum hterm
          _ = (S.card : ℝ) * Real.exp (-β * (m : ℝ) ^ (α / p)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) * Real.exp (-β * (m : ℝ) ^ (α / p)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (Real.exp_pos _).le
          _ = Real.exp (-β * (m : ℝ) ^ (α / p)) * (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) :=
              mul_comm _ _
    _ ≤ B := hB M

private lemma exists_shell_card_const {p : ℝ} (hp : 0 < p) :
    ∃ C₁ > 0,
      (∀ d m : ℕ, 1 ≤ d → m < d →
        (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) ≤
          Real.exp (C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ)))) ∧
      (∀ d m : ℕ, 1 ≤ d → d ≤ m →
        (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) ≤
          Real.exp (C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)))) := by
  obtain ⟨C_s, hC_s, hsu⟩ := sparse_log_lpLatticeCard_upper hp
  obtain ⟨C_d, hC_d, hdu⟩ := dense_log_lpLatticeCard_upper hp
  set C₁ : ℝ := max C_s C_d
  refine ⟨C₁, lt_max_of_lt_left hC_s, fun d m _ hmd ↦ ?_, fun d m hd hdm ↦ ?_⟩
  · have hcard_pos : (0 : ℝ) < (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
        (one_le_lpLatticeCard (d := d) (Nat.cast_nonneg _) hp)
    rw [← Real.exp_log hcard_pos]
    apply Real.exp_le_exp.mpr
    have hlog_le : Real.log (2 * (d : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤ Real.log (2 * (d : ℝ)) :=
      Real.log_le_log (by positivity)
        (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos m))
    have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
      have : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
      linarith
    have hle_Cs : C_s ≤ C₁ := le_max_left C_s C_d
    calc Real.log (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p)
        ≤ C_s * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ) / ((m + 1 : ℕ) : ℝ)) :=
          hsu d (m + 1) (Nat.succ_pos m) hmd
      _ ≤ C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ) / ((m + 1 : ℕ) : ℝ)) := by gcongr
      _ ≤ C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ)) := by gcongr
  · have hcard_pos : (0 : ℝ) < (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
        (one_le_lpLatticeCard (d := d) (Nat.cast_nonneg _) hp)
    rw [← Real.exp_log hcard_pos]
    apply Real.exp_le_exp.mpr
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hlog_le : Real.log (2 * ((m + 1 : ℕ) : ℝ) / (d : ℝ)) ≤
        Real.log (2 * ((m + 1 : ℕ) : ℝ)) :=
      Real.log_le_log (by positivity) (div_le_self (by positivity) hd1)
    have hlog_nn : 0 ≤ Real.log (2 * ((m + 1 : ℕ) : ℝ) / (d : ℝ)) := by
      apply Real.log_nonneg
      rw [one_le_div (by positivity : (0 : ℝ) < (d : ℝ))]
      have : (d : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ m + 1)
      linarith
    have hle_Cd : C_d ≤ C₁ := le_max_right C_s C_d
    calc Real.log (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p)
        ≤ C_d * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ) / (d : ℝ)) :=
          hdu d (m + 1) hd (by omega)
      _ ≤ C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ) / (d : ℝ)) := by gcongr
      _ ≤ C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)) := by gcongr

private lemma tendsto_log_rpow_div_rpow_atTop {k δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ ↦ (Real.log u) ^ k / u ^ δ) atTop (𝓝 0) := by
  simpa using (isLittleO_log_rpow_rpow_atTop k hδ).tendsto_div_nhds_zero

private lemma tendsto_log_const_mul_rpow_div_rpow_nat {c k δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) :
    Tendsto (fun d : ℕ ↦ (Real.log (c * (d : ℝ))) ^ k / (d : ℝ) ^ δ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ ↦
      c ^ δ * ((Real.log (c * (d : ℝ))) ^ k / (c * (d : ℝ)) ^ δ)) atTop (𝓝 0) := by
    have hcomp := (tendsto_log_rpow_div_rpow_atTop (k := k) hδ).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    simpa [mul_zero] using hcomp.const_mul (c ^ δ)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with d _
  rw [Real.mul_rpow hc.le (Nat.cast_nonneg d), ← mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hc δ).ne']

/-! ### Gevrey specializations of complexity comparison and upper/lower bounds -/

/-- Normalized average-case information complexity is bounded above by absolute complexity. -/
theorem infoComplexity_spectralAvgErr_nor_le_abs {d : ℕ} (hd : 1 ≤ d) {α β p ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hε : 0 < ε) :
    infoComplexity (spectralAvgErr α β p) .nor ε d ≤
      infoComplexity (spectralAvgErr α β p) .abs ε d := by
  apply infoComplexity_nor_le_abs hε (one_le_spectralAvgErr_zero hd hα hβ hp)
  have hsum := summable_gevreyEig hd hα hβ hp
  have htend : Tendsto (fun n : ℕ ↦ ∑' j : ℕ, gevreyEig d α β p (n + j)) atTop (𝓝 0) := by
    have hsplit : ∀ n : ℕ, (∑' j : ℕ, gevreyEig d α β p (n + j)) =
        (∑' j : ℕ, gevreyEig d α β p j) - ∑ j ∈ Finset.range n, gevreyEig d α β p j := by
      intro n
      have h1 := hsum.sum_add_tsum_nat_add n
      have hcomm : (∑' j : ℕ, gevreyEig d α β p (n + j)) =
          ∑' j : ℕ, gevreyEig d α β p (j + n) := tsum_congr fun j ↦ by rw [add_comm]
      linarith
    simp_rw [hsplit]
    simpa using (tendsto_const_nhds (x := ∑' j : ℕ, gevreyEig d α β p j)).sub
      hsum.hasSum.tendsto_sum_nat
  obtain ⟨N, hN⟩ :=
    Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp htend (ε ^ 2) (sq_pos_of_pos hε))
  refine ⟨N, ?_⟩
  have hle := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun j ↦ gevreyEig_nonneg d hβ.le _)] at hle
  rw [Set.mem_ofPred_eq, spectralAvgErr_def, Real.sqrt_le_left hε.le]
  exact hle.le

/-- Gevrey specialization of the sufficient condition for algebraic `(s, t)`-weak tractability. -/
theorem lemma_3_2_spectral {α β p t τ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (cri : ErrorCriterion) (ht : 0 < t) (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hlim : Tendsto (fun d : ℕ ↦
      Real.log ((∑' j : ℕ, (gevreyEig d α β p j) ^ τ) ^ (1 / τ) /
        criValue (spectralAvgErr α β p 0 d) cri) / (d : ℝ) ^ t) atTop (𝓝 0))
    {s : ℝ} (hs : 0 < s) :
    IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  have hcongr : infoComplexity (spectralAvgErr α β p) cri =
      infoComplexity (fun n d ↦ Real.sqrt (∑' j : ℕ, gevreyEig d α β p (n + j))) cri := by
    funext ε d
    exact infoComplexity_congr (fun n k ↦ spectralAvgErr_def α β p n k) cri ε d
  rw [hcongr]
  have hcri_eq : ∀ d : ℕ,
      criValue (Real.sqrt (∑' j : ℕ, gevreyEig d α β p j)) cri =
        criValue (spectralAvgErr α β p 0 d) cri := by
    intro d; congr 1; rw [spectralAvgErr_def]; simp
  have hcri_ge : ∀ d ≥ 1, 1 ≤ criValue (spectralAvgErr α β p 0 d) cri := by
    intro d hd
    cases cri with
    | abs => simp
    | nor => simp only [criValue_nor]; exact one_le_spectralAvgErr_zero hd hα hβ hp
  have hcri_sq_le : ∀ d ≥ 1,
      (criValue (spectralAvgErr α β p 0 d) cri) ^ 2 ≤ ∑' j : ℕ, gevreyEig d α β p j := by
    intro d hd
    rw [tsum_gevreyEig_eq_gevreyTrace hd hα hβ hp]
    cases cri with
    | abs => simp only [criValue_abs, one_pow]; exact one_le_gevreyTrace hα hβ hp
    | nor => simp only [criValue_nor]; exact (spectralAvgErr_zero_sq hd hα hβ hp).le
  have htsum_le : ∀ d ≥ 1,
      (∑' j : ℕ, gevreyEig d α β p j) ≤ (∑' j : ℕ, (gevreyEig d α β p j) ^ τ) ^ (1 / τ) := by
    intro d hd
    set Sτ : ℝ := ∑' j : ℕ, (gevreyEig d α β p j) ^ τ
    set S : ℝ := Sτ ^ (1 / τ)
    have hsum1 := summable_gevreyEig hd hα hβ hp
    have hsumτ := summable_gevreyEig_rpow hd hα hβ hp hτ0
    have hSτ_ge : 1 ≤ Sτ := by
      calc (1 : ℝ) = (gevreyEig d α β p 0) ^ τ := by
            rw [gevreyEig_zero d hα hβ.le hp, Real.one_rpow]
        _ ≤ Sτ := hsumτ.le_tsum 0 fun j _ ↦ Real.rpow_nonneg (gevreyEig_nonneg d hβ.le j) τ
    have hSτ_pos : 0 < Sτ := lt_of_lt_of_le zero_lt_one hSτ_ge
    have hS_pos : 0 < S := Real.rpow_pos_of_pos hSτ_pos (1 / τ)
    have hS_rpow : S ^ τ = Sτ := by
      simp only [S]
      rw [← Real.rpow_mul hSτ_pos.le, one_div_mul_cancel hτ0.ne', Real.rpow_one]
    have hpoint : ∀ j : ℕ, gevreyEig d α β p j / S ≤ (gevreyEig d α β p j / S) ^ τ := by
      intro j
      have haj_pos : 0 < gevreyEig d α β p j := gevreyEig_pos hd hα hβ hp j
      have haj_le_S : gevreyEig d α β p j ≤ S := by
        have hleτ : (gevreyEig d α β p j) ^ τ ≤ Sτ :=
          hsumτ.le_tsum j fun k _ ↦ Real.rpow_nonneg (gevreyEig_nonneg d hβ.le k) τ
        have hpow := Real.rpow_le_rpow (Real.rpow_nonneg haj_pos.le τ) hleτ (one_div_pos.mpr hτ0).le
        rwa [← Real.rpow_mul haj_pos.le, mul_one_div_cancel hτ0.ne', Real.rpow_one] at hpow
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (div_pos haj_pos hS_pos)
        ((div_le_one hS_pos).mpr haj_le_S) hτ1.le
    have hdiv_sum : (∑' j : ℕ, gevreyEig d α β p j) / S ≤ 1 := by
      calc (∑' j : ℕ, gevreyEig d α β p j) / S
          = ∑' j : ℕ, gevreyEig d α β p j / S := tsum_div_const.symm
        _ ≤ ∑' j : ℕ, (gevreyEig d α β p j / S) ^ τ := by
            have h2 : Summable fun j ↦ (gevreyEig d α β p j / S) ^ τ :=
              (hsumτ.div_const (S ^ τ)).congr fun j ↦ by
                rw [Real.div_rpow (gevreyEig_nonneg d hβ.le j) hS_pos.le]
            exact (hsum1.div_const S).tsum_le_tsum hpoint h2
        _ = (∑' j : ℕ, (gevreyEig d α β p j) ^ τ) / S ^ τ := by
            simp_rw [Real.div_rpow (gevreyEig_nonneg d hβ.le _) hS_pos.le]; exact tsum_div_const
        _ = 1 := by rw [hS_rpow]; exact div_self hSτ_pos.ne'
    exact (div_le_one hS_pos).mp hdiv_sum
  have hlim_sq : Tendsto (fun d : ℕ ↦
      Real.log ((∑' j : ℕ, (gevreyEig d α β p j) ^ τ) ^ (1 / τ) /
        (criValue (Real.sqrt (∑' j : ℕ, gevreyEig d α β p j)) cri) ^ 2) / (d : ℝ) ^ t)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [hcri_eq d]
      have hC_pos : 0 < criValue (spectralAvgErr α β p 0 d) cri :=
        lt_of_lt_of_le zero_lt_one (hcri_ge d hd)
      have h1 : 1 ≤ (∑' j : ℕ, (gevreyEig d α β p j) ^ τ) ^ (1 / τ) /
          (criValue (spectralAvgErr α β p 0 d) cri) ^ 2 :=
        (one_le_div (sq_pos_of_pos hC_pos)).mpr ((hcri_sq_le d hd).trans (htsum_le d hd))
      exact div_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (Nat.cast_nonneg d) t)
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [hcri_eq d]
      have hC_ge := hcri_ge d hd
      have hC_pos : 0 < criValue (spectralAvgErr α β p 0 d) cri := lt_of_lt_of_le zero_lt_one hC_ge
      have hS_pos : 0 < (∑' j : ℕ, (gevreyEig d α β p j) ^ τ) ^ (1 / τ) :=
        lt_of_lt_of_le (sq_pos_of_pos hC_pos) ((hcri_sq_le d hd).trans (htsum_le d hd))
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) t)
      apply Real.log_le_log (div_pos hS_pos (sq_pos_of_pos hC_pos))
      exact div_le_div_of_nonneg_left hS_pos.le hC_pos (by nlinarith)
  exact algWeaklyTractableST_of_rpow_sum_tendsto ht
    (fun d _ j ↦ gevreyEig_nonneg d hβ.le j)
    (fun d _ ↦ gevreyEig_antitone d hβ.le)
    (fun d hd ↦ by rw [hcri_eq d]; exact lt_of_lt_of_le zero_lt_one (hcri_ge d hd))
    τ hτ0 hτ1
    (fun d hd ↦ summable_gevreyEig_rpow hd hα hβ hp hτ0)
    hlim_sq hs

/-- Gevrey specialization of the normalized average-case information complexity lower bound. -/
theorem lemma_3_3_spectral {d : ℕ} (hd : 1 ≤ d) {α β p ε : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hε0 : 0 < ε) :
    (1 - ε ^ 2) * gevreyTrace d α β p ≤
      (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ) := by
  have hcongr : infoComplexity (spectralAvgErr α β p) .nor ε d =
      infoComplexity (fun n k ↦ Real.sqrt (∑' j : ℕ, gevreyEig k α β p (n + j))) .nor ε d :=
    infoComplexity_congr (fun n k ↦ spectralAvgErr_def α β p n k) .nor ε d
  rw [hcongr, ← tsum_gevreyEig_eq_gevreyTrace hd hα hβ hp]
  exact infoComplexity_nor_ge_of_antitone_tail (lam := fun k j ↦ gevreyEig k α β p j)
    (gevreyEig_nonneg d hβ.le)
    (gevreyEig_antitone d hβ.le)
    (gevreyEig_zero d hα hβ.le hp)
    (summable_gevreyEig hd hα hβ hp)
    hε0

/-! ### Trace and half-trace estimates -/

/-- Product factorization upper bound on the half-power trace when `p ≤ α`. -/
theorem gevreyHalfTrace_le_pow_of_le {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hpa : p ≤ α) :
    gevreyHalfTrace d α β p ≤ (∑' h : ℤ, Real.exp (-β * (|(h : ℝ)|) ^ p)) ^ d := by
  rw [gevreyHalfTrace_def]
  have h1d := summable_exp_neg_mul_abs_rpow_int hβ hp
  have hprod := summable_and_tsum_prod_fin_int' (d := d)
    (f := fun h : ℤ ↦ Real.exp (-β * (|(h : ℝ)|) ^ p)) (fun _ ↦ (Real.exp_pos _).le) h1d
  rw [← hprod.2]
  refine (summable_gevreyHalfWeight hα hβ hp).tsum_le_tsum (fun k ↦ ?_) hprod.1
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum_eq : ∑ i : Fin d, (-β * (|(k i : ℝ)|) ^ p) = -β * lpPowSum p k := by
    rw [lpPowSum_def, ← Finset.mul_sum]
  rw [hsum_eq]
  have hle := lpPowSum_le_lpNorm_rpow hp hpa k
  nlinarith

/-- Universal upper bound on the half-power trace for all `α, β, p > 0`. -/
theorem exists_const_gevreyHalfTrace_le_exp_d_log {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∃ C > 0, ∃ C' > 0, ∀ d : ℕ, 1 ≤ d →
      gevreyHalfTrace d α β p ≤ C * Real.exp (C' * (d : ℝ) * Real.log (2 * (d : ℝ))) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hpa : p ≤ α
  · set A : ℝ := ∑' h : ℤ, Real.exp (-β * (|(h : ℝ)|) ^ p)
    have hA_gt : 1 < A := one_lt_tsum_int_exp_neg_rpow hβ hp
    have hlogA : 0 < Real.log A := Real.log_pos hA_gt
    refine ⟨1, zero_lt_one, Real.log A / Real.log 2, div_pos hlogA hlog2, fun d hd ↦ ?_⟩
    rw [one_mul]
    have hlogd : Real.log 2 ≤ Real.log (2 * (d : ℝ)) := by
      apply Real.log_le_log (by norm_num)
      have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
      linarith
    calc gevreyHalfTrace d α β p ≤ A ^ d := gevreyHalfTrace_le_pow_of_le hα hβ hp hpa
      _ = Real.exp ((d : ℝ) * Real.log A) := by
          rw [Real.exp_nat_mul, Real.exp_log (lt_trans zero_lt_one hA_gt)]
      _ ≤ Real.exp ((Real.log A / Real.log 2) * (d : ℝ) * Real.log (2 * (d : ℝ))) := by
          apply Real.exp_le_exp.mpr
          calc (d : ℝ) * Real.log A
              = (Real.log A / Real.log 2) * (d : ℝ) * Real.log 2 := by field_simp [hlog2.ne']
            _ ≤ (Real.log A / Real.log 2) * (d : ℝ) * Real.log (2 * (d : ℝ)) := by gcongr
  · push Not at hpa
    obtain ⟨C₁, hC₁, hsparse, hdense⟩ := exists_shell_card_const hp
    set γ : ℝ := α / p
    have hγ : 0 < γ := div_pos hα hp
    have hsum1 : Summable fun m : ℕ ↦ Real.exp (-β * (m : ℝ) ^ γ) :=
      summable_exp_neg_mul_nat_rpow' hβ hγ
    have hsum2 : Summable fun m : ℕ ↦ Real.exp (-(β / 2) * (m : ℝ) ^ γ) :=
      summable_exp_neg_mul_nat_rpow' (by positivity) hγ
    set N₁ : ℝ := ∑' m : ℕ, Real.exp (-β * (m : ℝ) ^ γ)
    set N₂ : ℝ := ∑' m : ℕ, Real.exp (-(β / 2) * (m : ℝ) ^ γ)
    have hN₁ : 0 < N₁ := lt_of_lt_of_le (Real.exp_pos _)
      (hsum1.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
    have hN₂ : 0 < N₂ := lt_of_lt_of_le (Real.exp_pos _)
      (hsum2.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
    have hlim_m : Tendsto (fun m : ℕ ↦
        C₁ * Real.log (2 * ((m + 1 : ℕ) : ℝ)) / ((β / 2) * (m : ℝ) ^ (γ / 2))) atTop (𝓝 0) := by
      have hlog_lim : Tendsto (fun m : ℕ ↦
          (2 * C₁ / β) * (Real.log (4 * (m : ℝ)) / (m : ℝ) ^ (γ / 2))) atTop (𝓝 0) := by
        simpa [Real.rpow_one, mul_zero] using
          (tendsto_log_const_mul_rpow_div_rpow_nat (c := 4) (k := 1) (δ := γ / 2)
            (by norm_num) (by positivity)).const_mul (2 * C₁ / β)
      refine squeeze_zero' ?_ ?_ hlog_lim
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact div_nonneg (mul_nonneg hC₁.le (Real.log_nonneg (by push_cast; linarith)))
          (by positivity)
      · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        have hlog_le : Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤ Real.log (4 * (m : ℝ)) := by
          apply Real.log_le_log (by positivity); push_cast; linarith
        have heq : C₁ * Real.log (2 * ((m + 1 : ℕ) : ℝ)) / ((β / 2) * (m : ℝ) ^ (γ / 2)) =
            (2 * C₁ / β) * (Real.log (2 * ((m + 1 : ℕ) : ℝ)) / (m : ℝ) ^ (γ / 2)) := by
          field_simp [hβ.ne']
        rw [heq]; gcongr
    obtain ⟨M₀', hM₀'⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim_m 1 zero_lt_one)
    set M₀ : ℕ := max 2 M₀'
    have hM₀_bound : ∀ m : ℕ, M₀ ≤ m →
        C₁ * Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤ (β / 2) * (m : ℝ) ^ (γ / 2) := by
      intro m hm
      have hlt := hM₀' m (le_trans (le_max_right 2 M₀') hm)
      rw [Real.dist_eq, sub_zero] at hlt
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        have : 2 ≤ m := le_trans (le_max_left 2 M₀') hm; positivity
      exact (div_le_one (by positivity)).mp ((le_abs_self _).trans hlt.le)
    set K : ℝ := Real.log (2 * ((M₀ + 2 : ℕ) : ℝ)) / Real.log 2 + 2 / γ
    have hK_pos : 0 < K := by
      have hlog_nn : 0 ≤ Real.log (2 * ((M₀ + 2 : ℕ) : ℝ)) :=
        Real.log_nonneg (by push_cast; linarith)
      positivity
    set C' : ℝ := max C₁ (C₁ * K)
    refine ⟨2 * N₁ + N₂, by positivity, C', lt_max_of_lt_left hC₁, fun d hd ↦ ?_⟩
    apply gevreyHalfTrace_le_of_shell_sum_le hα hβ hp
    intro M
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hlogd_ge : Real.log 2 ≤ Real.log (2 * (d : ℝ)) :=
      Real.log_le_log (by norm_num) (by linarith)
    have hlogd_nn : 0 ≤ Real.log (2 * (d : ℝ)) := le_trans hlog2.le hlogd_ge
    set m₁ : ℕ := max M₀ ⌈(d : ℝ) ^ (2 / γ)⌉₊
    set f : ℕ → ℝ := fun m ↦
      Real.exp (-β * (m : ℝ) ^ γ) * (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ)
    have hsplit1 : ∑ m ∈ Finset.range M, f m =
        (∑ m ∈ (Finset.range M).filter (fun m ↦ m < d), f m) +
        (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬ m < d), f m) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m ↦ m < d) f).symm
    have hsplit2 : ∑ m ∈ (Finset.range M).filter (fun m ↦ ¬ m < d), f m =
        (∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < m₁), f m) +
        (∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < m₁), f m) :=
      (Finset.sum_filter_add_sum_filter_not _ (fun m ↦ m < m₁) f).symm
    have hI1 : ∑ m ∈ (Finset.range M).filter (fun m ↦ m < d), f m ≤
        N₁ * Real.exp (C₁ * (d : ℝ) * Real.log (2 * (d : ℝ))) := by
      calc ∑ m ∈ (Finset.range M).filter (fun m ↦ m < d), f m
          ≤ ∑ m ∈ (Finset.range M).filter (fun m ↦ m < d),
              Real.exp (-β * (m : ℝ) ^ γ) *
                Real.exp (C₁ * (d : ℝ) * Real.log (2 * (d : ℝ))) := by
            apply Finset.sum_le_sum; intro m hm
            have hmd : m < d := (Finset.mem_filter.mp hm).2
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            refine (hsparse d m hd hmd).trans (Real.exp_le_exp.mpr ?_)
            have hle_m : ((m + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hmd
            gcongr
        _ = (∑ m ∈ (Finset.range M).filter (fun m ↦ m < d), Real.exp (-β * (m : ℝ) ^ γ)) *
              Real.exp (C₁ * (d : ℝ) * Real.log (2 * (d : ℝ))) := (Finset.sum_mul ..).symm
        _ ≤ N₁ * Real.exp (C₁ * (d : ℝ) * Real.log (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (hsum1.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
    have hm1_log : Real.log (2 * (m₁ : ℝ)) ≤ K * Real.log (2 * (d : ℝ)) := by
      have hpow_ge : (1 : ℝ) ≤ (d : ℝ) ^ (2 / γ) := Real.one_le_rpow hd1 (by positivity)
      have hm1_le : (m₁ : ℝ) ≤ ((M₀ + 2 : ℕ) : ℝ) * (d : ℝ) ^ (2 / γ) := by
        have hceil : (⌈(d : ℝ) ^ (2 / γ)⌉₊ : ℝ) ≤ (d : ℝ) ^ (2 / γ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        rw [show (m₁ : ℝ) = max (M₀ : ℝ) (⌈(d : ℝ) ^ (2 / γ)⌉₊ : ℝ) by simp only [m₁, Nat.cast_max]]
        apply max_le
        · calc (M₀ : ℝ) ≤ ((M₀ + 2 : ℕ) : ℝ) * 1 := by push_cast; linarith
            _ ≤ ((M₀ + 2 : ℕ) : ℝ) * (d : ℝ) ^ (2 / γ) := by gcongr
        · calc (⌈(d : ℝ) ^ (2 / γ)⌉₊ : ℝ) ≤ 2 * (d : ℝ) ^ (2 / γ) := by linarith
            _ ≤ ((M₀ + 2 : ℕ) : ℝ) * (d : ℝ) ^ (2 / γ) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity); push_cast; linarith
      have hm1_pos : (0 : ℝ) < (m₁ : ℝ) := by
        have : 2 ≤ m₁ := le_trans (le_max_left 2 M₀') (le_max_left _ _); positivity
      have hlogM_le : Real.log (2 * ((M₀ + 2 : ℕ) : ℝ)) ≤
          (Real.log (2 * ((M₀ + 2 : ℕ) : ℝ)) / Real.log 2) * Real.log (2 * (d : ℝ)) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hlogd_ge (Real.log_nonneg (by push_cast; linarith))
      have hlogd_le : (2 / γ) * Real.log (d : ℝ) ≤ (2 / γ) * Real.log (2 * (d : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) (by positivity)
      calc Real.log (2 * (m₁ : ℝ))
          ≤ Real.log (2 * ((M₀ + 2 : ℕ) : ℝ) * (d : ℝ) ^ (2 / γ)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log (2 * ((M₀ + 2 : ℕ) : ℝ)) + (2 / γ) * Real.log (d : ℝ) := by
            rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos (by positivity) _).ne',
              Real.log_rpow (by positivity)]
        _ ≤ (Real.log (2 * ((M₀ + 2 : ℕ) : ℝ)) / Real.log 2) * Real.log (2 * (d : ℝ)) +
              (2 / γ) * Real.log (2 * (d : ℝ)) := add_le_add hlogM_le hlogd_le
        _ = K * Real.log (2 * (d : ℝ)) := by simp only [K]; ring
    have hI23 : ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < m₁), f m ≤
        N₁ * Real.exp (C₁ * K * (d : ℝ) * Real.log (2 * (d : ℝ))) := by
      calc ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < m₁), f m
          ≤ ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < m₁),
              Real.exp (-β * (m : ℝ) ^ γ) *
                Real.exp (C₁ * K * (d : ℝ) * Real.log (2 * (d : ℝ))) := by
            apply Finset.sum_le_sum; intro m hm
            have hm1_lt : m < m₁ := (Finset.mem_filter.mp hm).2
            have hdm : d ≤ m := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
            refine (hdense d m hd hdm).trans (Real.exp_le_exp.mpr ?_)
            have hlog_m : Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤ Real.log (2 * (m₁ : ℝ)) := by
              apply Real.log_le_log (by positivity)
              have : ((m + 1 : ℕ) : ℝ) ≤ (m₁ : ℝ) := by exact_mod_cast hm1_lt
              linarith
            calc C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))
                ≤ C₁ * (d : ℝ) * Real.log (2 * (m₁ : ℝ)) := by gcongr
              _ ≤ C₁ * (d : ℝ) * (K * Real.log (2 * (d : ℝ))) := by gcongr
              _ = C₁ * K * (d : ℝ) * Real.log (2 * (d : ℝ)) := by ring
        _ = (∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < m₁),
              Real.exp (-β * (m : ℝ) ^ γ)) *
              Real.exp (C₁ * K * (d : ℝ) * Real.log (2 * (d : ℝ))) := (Finset.sum_mul ..).symm
        _ ≤ N₁ * Real.exp (C₁ * K * (d : ℝ) * Real.log (2 * (d : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (hsum1.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
    have hI24 : ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < m₁), f m ≤
        N₂ := by
      calc ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < m₁), f m
          ≤ ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < m₁),
              Real.exp (-(β / 2) * (m : ℝ) ^ γ) := by
            apply Finset.sum_le_sum; intro m hm
            have hm1_ge : m₁ ≤ m := not_lt.mp (Finset.mem_filter.mp hm).2
            have hdm : d ≤ m := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have hM₀_le : M₀ ≤ m := le_trans (le_max_left _ _) hm1_ge
            have hbound_log := hM₀_bound m hM₀_le
            have hd_le_pow : (d : ℝ) ≤ (m : ℝ) ^ (γ / 2) := by
              have h1 : (d : ℝ) ^ (2 / γ) ≤ (m : ℝ) :=
                (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hm1_ge)
              have hpow := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ γ / 2)
              have hexp : (2 / γ) * (γ / 2) = 1 := by field_simp [hγ.ne']
              rwa [← Real.rpow_mul (Nat.cast_nonneg d), hexp, Real.rpow_one] at hpow
            have hm_pos : (0 : ℝ) < (m : ℝ) := by
              have : 2 ≤ m := le_trans (le_max_left 2 M₀') hM₀_le; positivity
            have hsq : (m : ℝ) ^ (γ / 2) * (m : ℝ) ^ (γ / 2) = (m : ℝ) ^ γ := by
              rw [← Real.rpow_add hm_pos, add_halves]
            have hprod_le : C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤
                (β / 2) * (m : ℝ) ^ γ := by
              calc C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))
                  = (d : ℝ) * (C₁ * Real.log (2 * ((m + 1 : ℕ) : ℝ))) := by ring
                _ ≤ (m : ℝ) ^ (γ / 2) * ((β / 2) * (m : ℝ) ^ (γ / 2)) :=
                    mul_le_mul hd_le_pow hbound_log
                      (mul_nonneg hC₁.le (Real.log_nonneg (by push_cast; linarith))) (by positivity)
                _ = (β / 2) * ((m : ℝ) ^ (γ / 2) * (m : ℝ) ^ (γ / 2)) := by ring
                _ = (β / 2) * (m : ℝ) ^ γ := by rw [hsq]
            calc f m ≤ Real.exp (-β * (m : ℝ) ^ γ) *
                  Real.exp (C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) :=
                  mul_le_mul_of_nonneg_left (hdense d m hd hdm) (Real.exp_pos _).le
              _ = Real.exp (-β * (m : ℝ) ^ γ + C₁ * (d : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) :=
                  (Real.exp_add _ _).symm
              _ ≤ Real.exp (-(β / 2) * (m : ℝ) ^ γ) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ N₂ := hsum2.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le
    have hexp1 : Real.exp (C₁ * (d : ℝ) * Real.log (2 * (d : ℝ))) ≤
        Real.exp (C' * (d : ℝ) * Real.log (2 * (d : ℝ))) :=
      Real.exp_le_exp.mpr (by gcongr; exact le_max_left _ _)
    have hexp2 : Real.exp (C₁ * K * (d : ℝ) * Real.log (2 * (d : ℝ))) ≤
        Real.exp (C' * (d : ℝ) * Real.log (2 * (d : ℝ))) :=
      Real.exp_le_exp.mpr (by gcongr; exact le_max_right _ _)
    have hexp_ge1 : 1 ≤ Real.exp (C' * (d : ℝ) * Real.log (2 * (d : ℝ))) :=
      Real.one_le_exp (by positivity)
    rw [hsplit1, hsplit2]
    nlinarith [mul_le_mul_of_nonneg_left hexp1 hN₁.le, mul_le_mul_of_nonneg_left hexp2 hN₁.le,
      mul_le_mul_of_nonneg_left hexp_ge1 hN₂.le]

/-- Sharp sub-exponential upper bound on the half-power trace when `p < α`. -/
theorem exists_const_gevreyHalfTrace_le_exp_log_rpow {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hpa : p < α) :
    ∃ C > 0, ∃ C₂ > 0, ∀ d : ℕ, 1 ≤ d →
      gevreyHalfTrace d α β p ≤ C * Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) := by
  obtain ⟨C₁, hC₁, hsparse, hdense⟩ := exists_shell_card_const hp
  set γ : ℝ := α / p
  have hγ_gt : 1 < γ := (one_lt_div hp).mpr hpa
  have hγ : 0 < γ := lt_trans zero_lt_one hγ_gt
  have hsum1 : Summable fun m : ℕ ↦ Real.exp (-β * (m : ℝ) ^ γ) :=
    summable_exp_neg_mul_nat_rpow' hβ hγ
  have hsum2 : Summable fun m : ℕ ↦ Real.exp (-(β / 2) * (m : ℝ) ^ γ) :=
    summable_exp_neg_mul_nat_rpow' (by positivity) hγ
  set N₁ : ℝ := ∑' m : ℕ, Real.exp (-β * (m : ℝ) ^ γ)
  set N₂ : ℝ := ∑' m : ℕ, Real.exp (-(β / 2) * (m : ℝ) ^ γ)
  have hN₁ : 0 < N₁ := lt_of_lt_of_le (Real.exp_pos _)
    (hsum1.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  have hN₂ : 0 < N₂ := lt_of_lt_of_le (Real.exp_pos _)
    (hsum2.le_tsum 0 fun _ _ ↦ (Real.exp_pos _).le)
  have hlim_m : Tendsto (fun m : ℕ ↦
      C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)) /
        ((β / 2) * (m : ℝ) ^ γ)) atTop (𝓝 0) := by
    have hlog_lim : Tendsto (fun m : ℕ ↦
        (4 * C₁ / β) * (Real.log (4 * (m : ℝ)) / (m : ℝ) ^ (γ - 1))) atTop (𝓝 0) := by
      simpa [Real.rpow_one, mul_zero] using
        (tendsto_log_const_mul_rpow_div_rpow_nat (c := 4) (k := 1) (δ := γ - 1)
          (by norm_num) (sub_pos.mpr hγ_gt)).const_mul (4 * C₁ / β)
    refine squeeze_zero' ?_ ?_ hlog_lim
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by push_cast; linarith)))
        (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le zero_lt_one hm1
      have hlog_nn : 0 ≤ Real.log (2 * ((m + 1 : ℕ) : ℝ)) :=
        Real.log_nonneg (by push_cast; linarith)
      have hlog_le : Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤ Real.log (4 * (m : ℝ)) := by
        apply Real.log_le_log (by positivity); push_cast; linarith
      have hm_add : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
      have hpow_split : (m : ℝ) ^ γ = (m : ℝ) * (m : ℝ) ^ (γ - 1) := by
        conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
        rw [Real.rpow_add hm_pos, Real.rpow_one]
      have hbound : C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤
          C₁ * (2 * (m : ℝ)) * Real.log (4 * (m : ℝ)) := by gcongr
      calc C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)) /
            ((β / 2) * (m : ℝ) ^ γ)
          ≤ C₁ * (2 * (m : ℝ)) * Real.log (4 * (m : ℝ)) / ((β / 2) * (m : ℝ) ^ γ) :=
            div_le_div_of_nonneg_right hbound (by positivity)
        _ = (4 * C₁ / β) * (Real.log (4 * (m : ℝ)) / (m : ℝ) ^ (γ - 1)) := by
            rw [hpow_split]; field_simp [hβ.ne', hm_pos.ne']; ring
  obtain ⟨M₀', hM₀'⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hlim_m 1 zero_lt_one)
  set M₀ : ℕ := max 1 M₀'
  have hM₀_bound : ∀ m : ℕ, M₀ ≤ m →
      C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤ (β / 2) * (m : ℝ) ^ γ := by
    intro m hm
    have hlt := hM₀' m (le_trans (le_max_right 1 M₀') hm)
    rw [Real.dist_eq, sub_zero] at hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have : 1 ≤ m := le_trans (le_max_left 1 M₀') hm; positivity
    exact (div_le_one (by positivity)).mp ((le_abs_self _).trans hlt.le)
  set N₀ : ℝ := (M₀ : ℝ) * Real.exp (C₁ * (M₀ : ℝ) * Real.log (2 * (M₀ : ℝ)))
  have hN₀ : 0 ≤ N₀ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hαp : 0 < α - p := sub_pos.mpr hpa
  set q : ℝ := p / (α - p)
  have hq : 0 < q := div_pos hp hαp
  set C₂ : ℝ := C₁ * (4 * C₁ / β) ^ q + C₁ * ((Real.log 2) ^ q)⁻¹
  refine ⟨N₀ + 2 * N₂ + N₁, by positivity, C₂, by positivity, fun d hd ↦ ?_⟩
  apply gevreyHalfTrace_le_of_shell_sum_le hα hβ hp
  intro M
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have hlogd_ge : Real.log 2 ≤ Real.log (2 * (d : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlogd_pos : 0 < Real.log (2 * (d : ℝ)) := lt_of_lt_of_le hlog2 hlogd_ge
  set m₀ : ℕ := ⌊((4 * C₁ / β) * Real.log (2 * (d : ℝ))) ^ q⌋₊ + 1
  set f : ℕ → ℝ := fun m ↦
    Real.exp (-β * (m : ℝ) ^ γ) * (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ)
  have hsplit1 : ∑ m ∈ Finset.range M, f m =
      (∑ m ∈ (Finset.range M).filter (fun m ↦ m < d), f m) +
      (∑ m ∈ (Finset.range M).filter (fun m ↦ ¬ m < d), f m) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun m ↦ m < d) f).symm
  have hsplit_I1 : ∑ m ∈ (Finset.range M).filter (fun m ↦ m < d), f m =
      (∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ m < m₀), f m) +
      (∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ ¬ m < m₀), f m) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun m ↦ m < m₀) f).symm
  have hsplit_I2 : ∑ m ∈ (Finset.range M).filter (fun m ↦ ¬ m < d), f m =
      (∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < M₀), f m) +
      (∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < M₀), f m) :=
    (Finset.sum_filter_add_sum_filter_not _ (fun m ↦ m < M₀) f).symm
  have hdense_m : ∀ m : ℕ, d ≤ m →
      (lpLatticeCard d ((m + 1 : ℕ) : ℝ) p : ℝ) ≤
        Real.exp (C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) := by
    intro m hdm
    refine (hdense d m hd hdm).trans (Real.exp_le_exp.mpr ?_)
    have hle_d : (d : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ m + 1)
    have hlog_nn : 0 ≤ Real.log (2 * ((m + 1 : ℕ) : ℝ)) :=
      Real.log_nonneg (by push_cast; linarith)
    gcongr
  have hm0_bound : C₁ * (m₀ : ℝ) * Real.log (2 * (d : ℝ)) ≤
      C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
    have hm0_le : (m₀ : ℝ) ≤ ((4 * C₁ / β) * Real.log (2 * (d : ℝ))) ^ q + 1 := by
      simp only [m₀, Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (Real.rpow_nonneg (by positivity :
        0 ≤ (4 * C₁ / β) * Real.log (2 * (d : ℝ))) q)]
    have hpow_mul : (Real.log (2 * (d : ℝ))) ^ q * Real.log (2 * (d : ℝ)) =
        (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
      have hexp : q + 1 = α / (α - p) := by simp only [q]; field_simp [hαp.ne']; ring
      rw [← hexp, Real.rpow_add hlogd_pos, Real.rpow_one]
    have hlog_le_rpow : Real.log (2 * (d : ℝ)) ≤
        ((Real.log 2) ^ q)⁻¹ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
      have hq_le : (Real.log 2) ^ q ≤ (Real.log (2 * (d : ℝ))) ^ q :=
        Real.rpow_le_rpow hlog2.le hlogd_ge hq.le
      rw [← hpow_mul, ← mul_assoc]
      have h1 : 1 ≤ ((Real.log 2) ^ q)⁻¹ * (Real.log (2 * (d : ℝ))) ^ q := by
        rw [inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hlog2 q)]; exact hq_le
      nlinarith
    calc C₁ * (m₀ : ℝ) * Real.log (2 * (d : ℝ))
        ≤ C₁ * (((4 * C₁ / β) * Real.log (2 * (d : ℝ))) ^ q + 1) * Real.log (2 * (d : ℝ)) := by
          gcongr
      _ = C₁ * (4 * C₁ / β) ^ q * ((Real.log (2 * (d : ℝ))) ^ q * Real.log (2 * (d : ℝ))) +
            C₁ * Real.log (2 * (d : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hlogd_pos.le]; ring
      _ ≤ C₁ * (4 * C₁ / β) ^ q * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) +
            C₁ * (((Real.log 2) ^ q)⁻¹ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) := by
          rw [hpow_mul]; gcongr
      _ = C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by simp only [C₂]; ring
  have hI11 : ∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ m < m₀), f m ≤
      N₁ * Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) := by
    calc ∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ m < m₀), f m
        ≤ ∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ m < m₀),
            Real.exp (-β * (m : ℝ) ^ γ) *
              Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) := by
          apply Finset.sum_le_sum; intro m hm
          have hm0_lt : m < m₀ := (Finset.mem_filter.mp hm).2
          have hmd : m < d := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          refine (hsparse d m hd hmd).trans (Real.exp_le_exp.mpr ?_)
          have hle_m : ((m + 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm0_lt
          calc C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ))
              ≤ C₁ * (m₀ : ℝ) * Real.log (2 * (d : ℝ)) := by gcongr
            _ ≤ C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := hm0_bound
      _ = (∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ m < m₀),
            Real.exp (-β * (m : ℝ) ^ γ)) *
            Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) := (Finset.sum_mul ..).symm
      _ ≤ N₁ * Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) :=
          mul_le_mul_of_nonneg_right
            (hsum1.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le) (Real.exp_pos _).le
  have hI12 : ∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ ¬ m < m₀), f m ≤
      N₂ := by
    calc ∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ ¬ m < m₀), f m
        ≤ ∑ m ∈ ((Finset.range M).filter (fun m ↦ m < d)).filter (fun m ↦ ¬ m < m₀),
            Real.exp (-(β / 2) * (m : ℝ) ^ γ) := by
          apply Finset.sum_le_sum; intro m hm
          have hm0_ge : m₀ ≤ m := not_lt.mp (Finset.mem_filter.mp hm).2
          have hmd : m < d := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hm1 : 1 ≤ m := le_trans (Nat.succ_pos _) hm0_ge
          have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
          have hm_ge_base : ((4 * C₁ / β) * Real.log (2 * (d : ℝ))) ^ q ≤ (m : ℝ) := by
            have hlt : ((4 * C₁ / β) * Real.log (2 * (d : ℝ))) ^ q < (m₀ : ℝ) := by
              simp only [m₀, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
            exact hlt.le.trans (by exact_mod_cast hm0_ge)
          have hpow := Real.rpow_le_rpow (by positivity) hm_ge_base (sub_pos.mpr hγ_gt).le
          have hexp : q * (γ - 1) = 1 := by
            simp only [q, γ]; field_simp [hp.ne', hαp.ne']
          rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_one] at hpow
          have h4C : 4 * C₁ * Real.log (2 * (d : ℝ)) ≤ β * (m : ℝ) ^ (γ - 1) := by
            have hmul := mul_le_mul_of_nonneg_left hpow hβ.le
            have hcancel : β * ((4 * C₁ / β) * Real.log (2 * (d : ℝ))) =
                4 * C₁ * Real.log (2 * (d : ℝ)) := by field_simp [hβ.ne']
            linarith
          have hpow_split : (m : ℝ) * (m : ℝ) ^ (γ - 1) = (m : ℝ) ^ γ := by
            conv_rhs => rw [show γ = 1 + (γ - 1) by ring]
            rw [Real.rpow_add hm_pos, Real.rpow_one]
          have hm_add : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
            have : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1; push_cast; linarith
          have hlin : C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ)) ≤ (β / 2) * (m : ℝ) ^ γ := by
            calc C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ))
                ≤ C₁ * (2 * (m : ℝ)) * Real.log (2 * (d : ℝ)) := by gcongr
              _ = ((m : ℝ) / 2) * (4 * C₁ * Real.log (2 * (d : ℝ))) := by ring
              _ ≤ ((m : ℝ) / 2) * (β * (m : ℝ) ^ (γ - 1)) :=
                  mul_le_mul_of_nonneg_left h4C (by positivity)
              _ = (β / 2) * ((m : ℝ) * (m : ℝ) ^ (γ - 1)) := by ring
              _ = (β / 2) * (m : ℝ) ^ γ := by rw [hpow_split]
          calc f m ≤ Real.exp (-β * (m : ℝ) ^ γ) *
                Real.exp (C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ))) :=
                mul_le_mul_of_nonneg_left (hsparse d m hd hmd) (Real.exp_pos _).le
            _ = Real.exp (-β * (m : ℝ) ^ γ + C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * (d : ℝ))) :=
                (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(β / 2) * (m : ℝ) ^ γ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ N₂ := hsum2.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le
  have hI2a : ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < M₀), f m ≤
      N₀ := by
    set S := ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ m < M₀)
    have hcard_le : S.card ≤ M₀ := by
      have hsub : S ⊆ Finset.range M₀ := fun m hm ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hm).2
      exact (Finset.card_le_card hsub).trans (by simp)
    calc ∑ m ∈ S, f m
        ≤ ∑ _m ∈ S, Real.exp (C₁ * (M₀ : ℝ) * Real.log (2 * (M₀ : ℝ))) := by
          apply Finset.sum_le_sum; intro m hm
          have hM₀_lt : m < M₀ := (Finset.mem_filter.mp hm).2
          have hdm : d ≤ m := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hle1 : Real.exp (-β * (m : ℝ) ^ γ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have : 0 ≤ (m : ℝ) ^ γ := Real.rpow_nonneg (Nat.cast_nonneg m) γ; nlinarith)
          have hle_m : ((m + 1 : ℕ) : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_lt
          have hlog_le : Real.log (2 * ((m + 1 : ℕ) : ℝ)) ≤ Real.log (2 * (M₀ : ℝ)) :=
            Real.log_le_log (by positivity) (by linarith)
          have hlog_nn : 0 ≤ Real.log (2 * ((m + 1 : ℕ) : ℝ)) :=
            Real.log_nonneg (by push_cast; linarith)
          calc f m ≤ 1 * Real.exp (C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) :=
                mul_le_mul hle1 (hdense_m m hdm) (Nat.cast_nonneg _) zero_le_one
            _ = Real.exp (C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) := one_mul _
            _ ≤ Real.exp (C₁ * (M₀ : ℝ) * Real.log (2 * (M₀ : ℝ))) :=
                Real.exp_le_exp.mpr (by gcongr)
      _ = (S.card : ℝ) * Real.exp (C₁ * (M₀ : ℝ) * Real.log (2 * (M₀ : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N₀ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) (Real.exp_pos _).le
  have hI2b : ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < M₀), f m ≤
      N₂ := by
    calc ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < M₀), f m
        ≤ ∑ m ∈ ((Finset.range M).filter (fun m ↦ ¬ m < d)).filter (fun m ↦ ¬ m < M₀),
            Real.exp (-(β / 2) * (m : ℝ) ^ γ) := by
          apply Finset.sum_le_sum; intro m hm
          have hM₀_ge : M₀ ≤ m := not_lt.mp (Finset.mem_filter.mp hm).2
          have hdm : d ≤ m := not_lt.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hb := hM₀_bound m hM₀_ge
          calc f m ≤ Real.exp (-β * (m : ℝ) ^ γ) *
                Real.exp (C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (hdense_m m hdm) (Real.exp_pos _).le
            _ = Real.exp (-β * (m : ℝ) ^ γ +
                  C₁ * ((m + 1 : ℕ) : ℝ) * Real.log (2 * ((m + 1 : ℕ) : ℝ))) :=
                (Real.exp_add _ _).symm
            _ ≤ Real.exp (-(β / 2) * (m : ℝ) ^ γ) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ N₂ := hsum2.sum_le_tsum _ fun _ _ ↦ (Real.exp_pos _).le
  have hexp_ge1 : 1 ≤ Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) :=
    Real.one_le_exp (by positivity)
  rw [hsplit1, hsplit_I1, hsplit_I2]
  nlinarith [mul_le_mul_of_nonneg_left hexp_ge1 (by positivity : 0 ≤ N₀ + 2 * N₂)]

/-- Exponential lower bound on the trace `Λ_d` when `α ≤ p`. -/
theorem pow_le_gevreyTrace_of_le {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hap : α ≤ p) :
    (∑' h : ℤ, Real.exp (-2 * β * (|(h : ℝ)|) ^ p)) ^ d ≤ gevreyTrace d α β p := by
  rw [gevreyTrace_def]
  have h1d := summable_exp_neg_mul_abs_rpow_int (by positivity : 0 < 2 * β) hp
  have h1d' : Summable fun h : ℤ ↦ Real.exp (-2 * β * (|(h : ℝ)|) ^ p) :=
    h1d.congr fun h ↦ by ring_nf
  have hprod := summable_and_tsum_prod_fin_int' (d := d)
    (f := fun h : ℤ ↦ Real.exp (-2 * β * (|(h : ℝ)|) ^ p)) (fun _ ↦ (Real.exp_pos _).le) h1d'
  rw [← hprod.2]
  refine hprod.1.tsum_le_tsum (fun k ↦ ?_) (summable_gevreyWeight hα hβ hp)
  rw [gevreyWeight_def, ← Real.exp_sum]
  apply Real.exp_le_exp.mpr
  have hsum_eq : ∑ i : Fin d, (-2 * β * (|(k i : ℝ)|) ^ p) = -2 * β * lpPowSum p k := by
    rw [lpPowSum_def, ← Finset.mul_sum]
  rw [hsum_eq]
  have hle := lpNorm_rpow_le_lpPowSum hα hap k
  nlinarith

/-- Super-quasipolynomial lower bound on `log (Λ_d) / (1 + log d)` when `p < α`. -/
theorem exists_super_qpt_gevreyTrace_of_lt {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hpa : p < α) :
    Tendsto (fun d : ℕ ↦ Real.log (gevreyTrace d α β p) / (1 + Real.log (d : ℝ))) atTop atTop := by
  have hαp : 0 < α - p := sub_pos.mpr hpa
  set a : ℝ := 1 / (12 * β)
  have ha : 0 < a := by positivity
  set q : ℝ := p / (α - p)
  have hq : 0 < q := div_pos hp hαp
  set x : ℕ → ℝ := fun d ↦ (a * Real.log (2 * (d : ℝ))) ^ q
  have hlog2d_top : Tendsto (fun d : ℕ ↦ Real.log (2 * (d : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hx_top : Tendsto x atTop atTop :=
    (tendsto_rpow_atTop hq).comp (hlog2d_top.const_mul_atTop ha)
  have hx_div_d : Tendsto (fun d : ℕ ↦ x d / (d : ℝ)) atTop (𝓝 0) := by
    have h1 := (tendsto_log_const_mul_rpow_div_rpow_nat (c := 2) (k := q) (δ := 1)
      (by norm_num) zero_lt_one).const_mul (a ^ q)
    simp only [mul_zero, Real.rpow_one] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hlog_nn : 0 ≤ Real.log (2 * (d : ℝ)) :=
      Real.log_nonneg (by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith)
    simp only [x]; rw [Real.mul_rpow ha.le hlog_nn, mul_div_assoc]
  have hlogx_div : Tendsto (fun d : ℕ ↦ Real.log (x d) / Real.log (2 * (d : ℝ))) atTop (𝓝 0) := by
    have hlog_u : Tendsto (fun u : ℝ ↦ q * (Real.log a + Real.log u) / u) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ (q * Real.log a) / u) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun u : ℝ ↦ q * (Real.log u / u)) atTop (𝓝 0) := by
        simpa [Real.rpow_one, mul_zero] using
          (tendsto_log_rpow_div_rpow_atTop (k := 1) (δ := 1) zero_lt_one).const_mul q
      have hcomb := h1.add h2
      simp only [add_zero] at hcomb
      exact hcomb.congr fun u ↦ by ring
    refine (hlog_u.comp hlog2d_top).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hlog_pos : 0 < Real.log (2 * (d : ℝ)) :=
      Real.log_pos (by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith)
    dsimp [Function.comp_def, x]
    rw [Real.log_rpow (mul_pos ha hlog_pos), Real.log_mul ha.ne' hlog_pos.ne']
  have hev_x2 : ∀ᶠ d : ℕ in atTop, 2 ≤ x d := hx_top.eventually_ge_atTop 2
  have hev_xd : ∀ᶠ d : ℕ in atTop, x d ≤ (d : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      (Metric.tendsto_nhds.mp hx_div_d 1 zero_lt_one)] with d hd hlt
    rw [Real.dist_eq, sub_zero] at hlt
    exact (div_le_one (by positivity : (0 : ℝ) < (d : ℝ))).mp ((le_abs_self _).trans hlt.le)
  have hev_logx : ∀ᶠ d : ℕ in atTop, Real.log (x d) ≤ (1 / 2) * Real.log (2 * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      (Metric.tendsto_nhds.mp hlogx_div (1 / 2) (by norm_num))] with d hd hlt
    rw [Real.dist_eq, sub_zero] at hlt
    have hlog_pos : 0 < Real.log (2 * (d : ℝ)) :=
      Real.log_pos (by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith)
    exact (div_le_iff₀ hlog_pos).mp ((le_abs_self _).trans hlt.le)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K₀ : ℝ := 1 / Real.log 2 + 1
  have hK₀ : 0 < K₀ := by positivity
  set c₀ : ℝ := (β / (K₀ * (2 : ℝ) ^ (α / p))) * a ^ (α / (α - p))
  have hc₀ : 0 < c₀ := by positivity
  have hlow_top : Tendsto (fun d : ℕ ↦ c₀ * (Real.log (2 * (d : ℝ))) ^ q) atTop atTop :=
    ((tendsto_rpow_atTop hq).comp hlog2d_top).const_mul_atTop hc₀
  refine tendsto_atTop_mono' atTop ?_ hlow_top
  filter_upwards [Filter.eventually_ge_atTop 1, hev_x2, hev_xd, hev_logx] with d hd hx2 hxd hlogx
  set m₀ : ℕ := ⌊x d⌋₊
  have hm₀_ge1 : 1 ≤ m₀ := Nat.le_floor (by norm_num; linarith)
  have hm₀_le_x : (m₀ : ℝ) ≤ x d := Nat.floor_le (by linarith)
  have hx_half_le : x d / 2 ≤ (m₀ : ℝ) := by
    have hlt : x d < (m₀ : ℝ) + 1 := Nat.lt_floor_add_one (x d); linarith
  have hm₀_le_d : m₀ ≤ d := by exact_mod_cast hm₀_le_x.trans hxd
  have hlogd_ge : Real.log 2 ≤ Real.log (2 * (d : ℝ)) :=
    Real.log_le_log (by norm_num)
      (by have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith)
  have hlogd_pos : 0 < Real.log (2 * (d : ℝ)) := lt_of_lt_of_le hlog2 hlogd_ge
  have hlog_ratio : (1 / 2) * Real.log (2 * (d : ℝ)) ≤
      Real.log (2 * (d : ℝ) / (m₀ : ℝ)) := by
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
    rw [Real.log_div (by positivity) hm₀_pos.ne']
    have hlogm : Real.log (m₀ : ℝ) ≤ Real.log (x d) := Real.log_le_log hm₀_pos hm₀_le_x
    linarith
  have hcard_exp : 3 * β * (m₀ : ℝ) ^ (α / p) ≤
      (m₀ : ℝ) * Real.log (2 * (d : ℝ) / (m₀ : ℝ)) := by
    have hexp1 : q * (α / p) = α / (α - p) := by simp only [q]; field_simp [hp.ne', hαp.ne']
    have hexp2 : q + 1 = α / (α - p) := by simp only [q]; field_simp [hαp.ne']; ring
    have hx_pow : (x d) ^ (α / p) =
        (a * Real.log (2 * (d : ℝ))) ^ q * (a * Real.log (2 * (d : ℝ))) := by
      simp only [x]
      rw [← Real.rpow_mul (by positivity), hexp1, ← hexp2, Real.rpow_add (by positivity),
        Real.rpow_one]
    have hm_pow : (m₀ : ℝ) ^ (α / p) ≤ (x d) ^ (α / p) :=
      Real.rpow_le_rpow (Nat.cast_nonneg m₀) hm₀_le_x (div_pos hα hp).le
    calc 3 * β * (m₀ : ℝ) ^ (α / p)
        ≤ 3 * β * (x d) ^ (α / p) := mul_le_mul_of_nonneg_left hm_pow (by positivity)
      _ = (1 / 4) * (x d) * Real.log (2 * (d : ℝ)) := by
          rw [hx_pow]; simp only [x, a]; field_simp [hβ.ne']; ring
      _ = (x d / 2) * ((1 / 2) * Real.log (2 * (d : ℝ))) := by ring
      _ ≤ (m₀ : ℝ) * Real.log (2 * (d : ℝ) / (m₀ : ℝ)) :=
          mul_le_mul hx_half_le hlog_ratio (by positivity) (Nat.cast_nonneg m₀)
  have htrace_ge : (lpLatticeCard d (m₀ : ℝ) p : ℝ) *
      Real.exp (-2 * β * (m₀ : ℝ) ^ (α / p)) ≤ gevreyTrace d α β p := by
    classical
    have hfin := lpLatticeBall_finite (d := d) hp (m₀ : ℝ)
    rw [gevreyTrace_def]
    calc (lpLatticeCard d (m₀ : ℝ) p : ℝ) * Real.exp (-2 * β * (m₀ : ℝ) ^ (α / p))
        = ∑ _k ∈ hfin.toFinset, Real.exp (-2 * β * (m₀ : ℝ) ^ (α / p)) := by
          rw [Finset.sum_const, nsmul_eq_mul, lpLatticeCard_def, Set.ncard_eq_toFinset_card _ hfin]
      _ ≤ ∑ k ∈ hfin.toFinset, gevreyWeight α β p k := by
          apply Finset.sum_le_sum; intro k hk
          have hk' : lpPowSum p k ≤ (m₀ : ℝ) := mem_lpLatticeBall.mp (hfin.mem_toFinset.mp hk)
          rw [gevreyWeight_def, lpNorm_rpow_eq_lpPowSum_rpow]
          apply Real.exp_le_exp.mpr
          have hpow := Real.rpow_le_rpow (lpPowSum_nonneg p k) hk' (div_pos hα hp).le
          nlinarith
      _ ≤ ∑' k : Fin d → ℤ, gevreyWeight α β p k :=
          (summable_gevreyWeight hα hβ hp).sum_le_tsum hfin.toFinset fun k _ ↦
            gevreyWeight_nonneg α β p k
  have hlog_trace : β * (m₀ : ℝ) ^ (α / p) ≤ Real.log (gevreyTrace d α β p) := by
    have hcard_pos : (0 : ℝ) < (lpLatticeCard d (m₀ : ℝ) p : ℝ) := by
      exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one
        (one_le_lpLatticeCard (d := d) (Nat.cast_nonneg m₀) hp)
    have hlog_low := sparse_log_lpLatticeCard_lower hm₀_ge1 hm₀_le_d hp
    have hlog_le := Real.log_le_log (mul_pos hcard_pos (Real.exp_pos _)) htrace_ge
    rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
    linarith
  have hden_pos : 0 < 1 + Real.log (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith [Real.log_nonneg this]
  have hden_le : 1 + Real.log (d : ℝ) ≤ K₀ * Real.log (2 * (d : ℝ)) := by
    have h1 : 1 ≤ (1 / Real.log 2) * Real.log (2 * (d : ℝ)) := by
      rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlogd_ge
    have h2 : Real.log (d : ℝ) ≤ Real.log (2 * (d : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    simp only [K₀]; linarith
  have hnum_ge : (β / (2 : ℝ) ^ (α / p)) * a ^ (α / (α - p)) *
      (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) ≤ β * (m₀ : ℝ) ^ (α / p) := by
    have hexp1 : q * (α / p) = α / (α - p) := by simp only [q]; field_simp [hp.ne', hαp.ne']
    have hpow := Real.rpow_le_rpow (by positivity) hx_half_le (div_pos hα hp).le
    rw [Real.div_rpow (by linarith) (by norm_num : (0 : ℝ) ≤ 2)] at hpow
    have hxr : (x d) ^ (α / p) = a ^ (α / (α - p)) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
      simp only [x]
      rw [← Real.rpow_mul (by positivity), hexp1, Real.mul_rpow ha.le hlogd_pos.le]
    rw [hxr] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow hβ.le
    calc (β / (2 : ℝ) ^ (α / p)) * a ^ (α / (α - p)) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))
        = β * (a ^ (α / (α - p)) * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) /
            (2 : ℝ) ^ (α / p)) := by ring
      _ ≤ β * (m₀ : ℝ) ^ (α / p) := hmul
  have hpow_div : (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) / Real.log (2 * (d : ℝ)) =
      (Real.log (2 * (d : ℝ))) ^ q := by
    have hexp : q + 1 = α / (α - p) := by simp only [q]; field_simp [hαp.ne']; ring
    rw [← hexp, Real.rpow_add hlogd_pos, Real.rpow_one, mul_div_cancel_right₀ _ hlogd_pos.ne']
  calc c₀ * (Real.log (2 * (d : ℝ))) ^ q
      = (β / (2 : ℝ) ^ (α / p)) * a ^ (α / (α - p)) *
          (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) / (K₀ * Real.log (2 * (d : ℝ))) := by
        rw [← hpow_div]; simp only [c₀]
        have h2pow : (2 : ℝ) ^ (α / p) ≠ 0 :=
          (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne'
        field_simp [hK₀.ne', hlogd_pos.ne', h2pow]
    _ ≤ (β * (m₀ : ℝ) ^ (α / p)) / (1 + Real.log (d : ℝ)) := by
        calc (β / (2 : ℝ) ^ (α / p)) * a ^ (α / (α - p)) *
              (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) / (K₀ * Real.log (2 * (d : ℝ)))
            ≤ (β * (m₀ : ℝ) ^ (α / p)) / (K₀ * Real.log (2 * (d : ℝ))) :=
              div_le_div_of_nonneg_right hnum_ge (by positivity)
          _ ≤ (β * (m₀ : ℝ) ^ (α / p)) / (1 + Real.log (d : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    _ ≤ Real.log (gevreyTrace d α β p) / (1 + Real.log (d : ℝ)) :=
        div_le_div_of_nonneg_right hlog_trace hden_pos.le

/-! ### Complete algebraic tractability characterization for `spectralAvgErr` -/

private lemma isAlgWeaklyTractableST_spectralAvgErr_of_halfTrace_tendsto {α β p s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) (hs : 0 < s) (ht : 0 < t)
    {g : ℕ → ℝ} (hbound : ∀ d : ℕ, 1 ≤ d → Real.log (gevreyHalfTrace d α β p) ≤ g d)
    (hlim : Tendsto (fun d : ℕ ↦ (2 * g d) / (d : ℝ) ^ t) atTop (𝓝 0)) :
    IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  have habs : IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) .abs) s t := by
    refine lemma_3_2_spectral hα hβ hp .abs ht
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) ?_ hs
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [criValue_abs, div_one, tsum_gevreyEig_rpow_half_eq hd hα hβ hp]
      have h1 : 1 ≤ (gevreyHalfTrace d α β p) ^ (1 / (1 / 2 : ℝ)) :=
        Real.one_le_rpow (one_le_gevreyHalfTrace hα hβ hp) (by norm_num)
      exact div_nonneg (Real.log_nonneg h1) (Real.rpow_nonneg (Nat.cast_nonneg d) t)
    · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      rw [criValue_abs, div_one, tsum_gevreyEig_rpow_half_eq hd hα hβ hp]
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg d) t)
      have hpos : 0 < gevreyHalfTrace d α β p :=
        lt_of_lt_of_le zero_lt_one (one_le_gevreyHalfTrace hα hβ hp)
      rw [show (1 : ℝ) / (1 / 2 : ℝ) = (2 : ℝ) by norm_num, Real.log_rpow hpos]
      linarith [hbound d hd]
  cases cri with
  | abs => exact habs
  | nor =>
    exact isAlgWeaklyTractableST_of_le
      (fun d hd ε hε0 _ ↦ infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp hε0) habs

/-- For all `α, β, p > 0`, `spectralAvgErr` is ALG-`(s, t)`-WT for every `s > 0` and `t > 1`,
under both `abs` and `nor` error criteria. -/
theorem isAlgWeaklyTractableST_spectralAvgErr_of_one_lt_t {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs : 0 < s) (ht : 1 < t) :
    IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  obtain ⟨C, hC, C', hC', hbound⟩ := exists_const_gevreyHalfTrace_le_exp_d_log hα hβ hp
  refine isAlgWeaklyTractableST_spectralAvgErr_of_halfTrace_tendsto hα hβ hp cri hs
    (lt_trans zero_lt_one ht)
    (g := fun d ↦ Real.log C + C' * (d : ℝ) * Real.log (2 * (d : ℝ))) (fun d hd ↦ ?_) ?_
  · have hpos : 0 < gevreyHalfTrace d α β p :=
      lt_of_lt_of_le zero_lt_one (one_le_gevreyHalfTrace hα hβ hp)
    calc Real.log (gevreyHalfTrace d α β p)
        ≤ Real.log (C * Real.exp (C' * (d : ℝ) * Real.log (2 * (d : ℝ)))) :=
          Real.log_le_log hpos (hbound d hd)
      _ = Real.log C + C' * (d : ℝ) * Real.log (2 * (d : ℝ)) := by
          rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  · have h1 : Tendsto (fun d : ℕ ↦ (2 * Real.log C) / (d : ℝ) ^ t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (lt_trans zero_lt_one ht)).comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun d : ℕ ↦
        (2 * C') * (Real.log (2 * (d : ℝ)) / (d : ℝ) ^ (t - 1))) atTop (𝓝 0) := by
      simpa [Real.rpow_one, mul_zero] using
        (tendsto_log_const_mul_rpow_div_rpow_nat (c := 2) (k := 1) (δ := t - 1)
          (by norm_num) (sub_pos.mpr ht)).const_mul (2 * C')
    have hcomb := h1.add h2
    simp only [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hpow : (d : ℝ) ^ t = (d : ℝ) * (d : ℝ) ^ (t - 1) := by
      conv_lhs => rw [show t = 1 + (t - 1) by ring]
      rw [Real.rpow_add hd_pos, Real.rpow_one]
    rw [mul_add, add_div, hpow]
    field_simp [hd_pos.ne', (Real.rpow_pos_of_pos hd_pos (t - 1)).ne']

private lemma isAlgWeaklyTractableST_spectralAvgErr_of_lt {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hpa : p < α) (cri : ErrorCriterion)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  obtain ⟨C, hC, C₂, hC₂, hbound⟩ := exists_const_gevreyHalfTrace_le_exp_log_rpow hα hβ hp hpa
  refine isAlgWeaklyTractableST_spectralAvgErr_of_halfTrace_tendsto hα hβ hp cri hs ht
    (g := fun d ↦ Real.log C + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p))) (fun d hd ↦ ?_) ?_
  · have hpos : 0 < gevreyHalfTrace d α β p :=
      lt_of_lt_of_le zero_lt_one (one_le_gevreyHalfTrace hα hβ hp)
    calc Real.log (gevreyHalfTrace d α β p)
        ≤ Real.log (C * Real.exp (C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)))) :=
          Real.log_le_log hpos (hbound d hd)
      _ = Real.log C + C₂ * (Real.log (2 * (d : ℝ))) ^ (α / (α - p)) := by
          rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  · have h1 : Tendsto (fun d : ℕ ↦ (2 * Real.log C) / (d : ℝ) ^ t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun d : ℕ ↦
        (2 * C₂) * ((Real.log (2 * (d : ℝ))) ^ (α / (α - p)) / (d : ℝ) ^ t)) atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_log_const_mul_rpow_div_rpow_nat (c := 2) (k := α / (α - p))
          (by norm_num) ht).const_mul (2 * C₂)
    have hcomb := h1.add h2
    simp only [add_zero] at hcomb
    exact hcomb.congr fun d ↦ by ring

private lemma not_isAlgWeaklyTractableST_of_le {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (hap : α ≤ p) (cri : ErrorCriterion)
    {s t : ℝ} (ht1 : t ≤ 1) :
    ¬ IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t := by
  intro hwt
  have hnor : IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) .nor) s t := by
    cases cri with
    | nor => exact hwt
    | abs =>
      exact isAlgWeaklyTractableST_of_le
        (fun d hd ε hε0 _ ↦ infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp hε0) hwt
  set A : ℝ := ∑' h : ℤ, Real.exp (-2 * β * (|(h : ℝ)|) ^ p)
  have hA_gt : 1 < A := by
    have h := one_lt_tsum_int_exp_neg_rpow (by positivity : 0 < 2 * β) hp
    convert h using 2; ext h'; ring_nf
  have hlogA : 0 < Real.log A := Real.log_pos hA_gt
  rw [isAlgWeaklyTractableST_iff] at hnor
  obtain ⟨M, hM⟩ := hnor (Real.log A / 2) (by positivity)
  set D : ℕ := max 1 (max ⌈M⌉₊ (⌈((Real.log A / 2) * (2 : ℝ) ^ s - Real.log (3 / 4)) /
    (Real.log A / 2)⌉₊ + 1))
  have hD1 : 1 ≤ D := le_max_left _ _
  have hgeM : M ≤ ((1 / 2 : ℝ))⁻¹ + (D : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : (⌈M⌉₊ : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast le_trans (le_max_left _ _) (le_max_right 1 _)
    norm_num; linarith
  have hlt := hM D hD1 (1 / 2) (by norm_num) (by norm_num) hgeM
  have hlow : (3 / 4 : ℝ) * A ^ D ≤
      (infoComplexity (spectralAvgErr α β p) .nor (1 / 2) D : ℝ) := by
    have h1 := lemma_3_3_spectral hD1 hα hβ hp (by norm_num : (0 : ℝ) < 1 / 2)
    have h2 := pow_le_gevreyTrace_of_le (d := D) hα hβ hp hap
    have h34 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
    rw [h34] at h1
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans h1
  have hlog_low : Real.log (3 / 4) + (D : ℝ) * Real.log A ≤
      Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .nor (1 / 2) D : ℝ)) := by
    have hpos : 0 < (3 / 4 : ℝ) * A ^ D :=
      mul_pos (by norm_num) (pow_pos (lt_trans zero_lt_one hA_gt) D)
    calc Real.log (3 / 4) + (D : ℝ) * Real.log A
        = Real.log ((3 / 4 : ℝ) * A ^ D) := by
          rw [Real.log_mul (by norm_num) (pow_pos (lt_trans zero_lt_one hA_gt) D).ne', Real.log_pow]
      _ ≤ Real.log (max 1 (infoComplexity (spectralAvgErr α β p) .nor (1 / 2) D : ℝ)) :=
          Real.log_le_log hpos (hlow.trans (le_max_right _ _))
  have hden_pos : 0 < (1 / 2 : ℝ) ^ (-s) + (D : ℝ) ^ t := by positivity
  rw [div_lt_iff₀ hden_pos] at hlt
  have hpow_half : (1 / 2 : ℝ) ^ (-s) = (2 : ℝ) ^ s := by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have hDt_le : (D : ℝ) ^ t ≤ (D : ℝ) := by
    have hD_ge : (1 : ℝ) ≤ (D : ℝ) := Nat.one_le_cast.mpr hD1
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hD_ge ht1
  have hD_big :
      ((Real.log A / 2) * (2 : ℝ) ^ s - Real.log (3 / 4)) / (Real.log A / 2) < (D : ℝ) := by
    have h1 : ((Real.log A / 2) * (2 : ℝ) ^ s - Real.log (3 / 4)) / (Real.log A / 2) ≤
        (⌈((Real.log A / 2) * (2 : ℝ) ^ s - Real.log (3 / 4)) / (Real.log A / 2)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ⌈((Real.log A / 2) * (2 : ℝ) ^ s - Real.log (3 / 4)) / (Real.log A / 2)⌉₊ < D :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) (le_max_right 1 _))
    exact lt_of_le_of_lt h1 (by exact_mod_cast h2)
  have hD_big' := (div_lt_iff₀ (by positivity : 0 < Real.log A / 2)).mp hD_big
  rw [hpow_half] at hlt
  have hmul_le : (Real.log A / 2) * ((2 : ℝ) ^ s + (D : ℝ) ^ t) ≤
      (Real.log A / 2) * ((2 : ℝ) ^ s + (D : ℝ)) := by gcongr
  nlinarith

/-- Algebraic `(s, t)`-weak tractability for `s > 0` and `0 < t ≤ 1` holds if and only if
`p < α`. -/
theorem isAlgWeaklyTractableST_spectralAvgErr_iff_of_t_le_one {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion)
    {s t : ℝ} (hs : 0 < s) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    IsAlgWeaklyTractableST (infoComplexity (spectralAvgErr α β p) cri) s t ↔ p < α := by
  constructor
  · intro h
    by_contra hle
    push Not at hle
    exact not_isAlgWeaklyTractableST_of_le hα hβ hp hle cri ht1 h
  · intro hpa
    exact isAlgWeaklyTractableST_spectralAvgErr_of_lt hα hβ hp hpa cri hs ht0

/-- Algebraic weak tractability holds if and only if `p < α`. -/
theorem isAlgWT_spectralAvgErr_iff {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    IsAlgWT (infoComplexity (spectralAvgErr α β p) cri) ↔ p < α := by
  rw [isAlgWT_iff]
  exact isAlgWeaklyTractableST_spectralAvgErr_iff_of_t_le_one hα hβ hp cri zero_lt_one zero_lt_one
    le_rfl

/-- Algebraic uniform weak tractability holds if and only if `p < α`. -/
theorem isAlgUWT_spectralAvgErr_iff {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    IsAlgUWT (infoComplexity (spectralAvgErr α β p) cri) ↔ p < α := by
  rw [isAlgUWT_iff]
  constructor
  · intro huwt
    exact (isAlgWeaklyTractableST_spectralAvgErr_iff_of_t_le_one hα hβ hp cri
      zero_lt_one zero_lt_one le_rfl).mp (huwt 1 zero_lt_one 1 zero_lt_one)
  · intro hpa s hs t ht
    exact isAlgWeaklyTractableST_spectralAvgErr_of_lt hα hβ hp hpa cri hs ht

/-- `spectralAvgErr` is never algebraically quasi-polynomially tractable. -/
theorem not_isAlgQPT_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsAlgQPT (infoComplexity (spectralAvgErr α β p) cri) := by
  intro hqpt
  by_cases hap : α ≤ p
  · have huwt := isAlgUWT_of_isAlgQPT hqpt
    have hlt := (isAlgUWT_spectralAvgErr_iff hα hβ hp cri).mp huwt
    linarith
  · push Not at hap
    rw [isAlgQPT_iff] at hqpt
    rcases hqpt with ⟨C, hC, t, ht, hle⟩
    have hupper : ∀ d : ℕ, 1 ≤ d →
        Real.log (gevreyTrace d α β p) / (1 + Real.log (d : ℝ)) ≤
          |Real.log C - Real.log (3 / 4)| + t * (1 + Real.log 2) := by
      intro d hd
      have h1 := lemma_3_3_spectral hd hα hβ hp (by norm_num : (0 : ℝ) < 1 / 2)
      have h34 : (1 : ℝ) - (1 / 2 : ℝ) ^ 2 = 3 / 4 := by norm_num
      rw [h34] at h1
      have hnor_le : (infoComplexity (spectralAvgErr α β p) .nor (1 / 2) d : ℝ) ≤
          (infoComplexity (spectralAvgErr α β p) cri (1 / 2) d : ℝ) := by
        cases cri with
        | nor => exact le_rfl
        | abs =>
          exact Nat.cast_le.mpr
            (infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp (by norm_num))
      have hcomb : (3 / 4 : ℝ) * gevreyTrace d α β p ≤
          C * Real.exp (t * (1 + Real.log (d : ℝ)) * (1 + Real.log (1 / 2 : ℝ)⁻¹)) :=
        h1.trans (hnor_le.trans (hle d hd (1 / 2) (by norm_num) (by norm_num)))
      have htr_pos : 0 < gevreyTrace d α β p :=
        lt_of_lt_of_le zero_lt_one (one_le_gevreyTrace hα hβ hp)
      have hlog_le := Real.log_le_log (mul_pos (by norm_num) htr_pos) hcomb
      rw [Real.log_mul (by norm_num) htr_pos.ne', Real.log_mul hC.ne' (Real.exp_pos _).ne',
        Real.log_exp] at hlog_le
      have hinv2 : ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 := by norm_num
      rw [hinv2] at hlog_le
      have hden_ge : 1 ≤ 1 + Real.log (d : ℝ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd; linarith [Real.log_nonneg this]
      have hden_pos : 0 < 1 + Real.log (d : ℝ) := lt_of_lt_of_le zero_lt_one hden_ge
      rw [div_le_iff₀ hden_pos]
      have habs : Real.log C - Real.log (3 / 4) ≤ |Real.log C - Real.log (3 / 4)| := le_abs_self _
      nlinarith [abs_nonneg (Real.log C - Real.log (3 / 4))]
    set B : ℝ := |Real.log C - Real.log (3 / 4)| + t * (1 + Real.log 2) + 1
    have htend := exists_super_qpt_gevreyTrace_of_lt hα hβ hp hap
    obtain ⟨D, hD⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop B)
    have hge := hD (max 1 D) (le_max_right 1 D)
    have hleB := hupper (max 1 D) (le_max_left 1 D)
    linarith

/-- `spectralAvgErr` is never algebraically polynomially tractable. -/
theorem not_isAlgPT_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsAlgPT (infoComplexity (spectralAvgErr α β p) cri) :=
  fun hpt ↦ not_isAlgQPT_spectralAvgErr hα hβ hp cri (isAlgQPT_of_isAlgPT hpt)

/-- `spectralAvgErr` is never algebraically strongly polynomially tractable. -/
theorem not_isAlgSPT_spectralAvgErr {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    ¬ IsAlgSPT (infoComplexity (spectralAvgErr α β p) cri) :=
  fun hspt ↦ not_isAlgPT_spectralAvgErr hα hβ hp cri (isAlgPT_of_isAlgSPT hspt)

/-- `spectralAvgErr` suffers from the curse of dimensionality if and only if `α ≤ p`. -/
theorem suffersCurseOfDim_spectralAvgErr_iff {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (cri : ErrorCriterion) :
    SuffersCurseOfDim (infoComplexity (spectralAvgErr α β p) cri) ↔ α ≤ p := by
  constructor
  · intro hcod
    by_contra hlt
    push Not at hlt
    have hwt := (isAlgWT_spectralAvgErr_iff hα hβ hp cri).mpr hlt
    exact not_suffersCurseOfDim_of_isAlgWT hwt hcod
  · intro hap
    rw [suffersCurseOfDim_iff]
    set A : ℝ := ∑' h : ℤ, Real.exp (-2 * β * (|(h : ℝ)|) ^ p)
    have hA_gt : 1 < A := by
      have h := one_lt_tsum_int_exp_neg_rpow (by positivity : 0 < 2 * β) hp
      convert h using 2; ext h'; ring_nf
    refine ⟨3 / 4, by norm_num, 1 / 2, by norm_num, A - 1, sub_pos.mpr hA_gt,
      fun ε hε0 hε_le hε1 ↦ ?_⟩
    have hsub : Set.Ici (1 : ℕ) ⊆
        {d : ℕ | 1 ≤ d ∧ (3 / 4 : ℝ) * (1 + (A - 1)) ^ d ≤
          (infoComplexity (spectralAvgErr α β p) cri ε d : ℝ)} := by
      intro d hd
      rw [Set.mem_Ici] at hd
      refine ⟨hd, ?_⟩
      rw [add_sub_cancel]
      have h1 := lemma_3_3_spectral hd hα hβ hp hε0
      have h2 := pow_le_gevreyTrace_of_le (d := d) hα hβ hp hap
      have h34 : (3 / 4 : ℝ) ≤ 1 - ε ^ 2 := by nlinarith
      have htr_nn : 0 ≤ gevreyTrace d α β p :=
        le_trans zero_le_one (one_le_gevreyTrace hα hβ hp)
      have hnor_le : (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ) ≤
          (infoComplexity (spectralAvgErr α β p) cri ε d : ℝ) := by
        cases cri with
        | nor => exact le_rfl
        | abs => exact Nat.cast_le.mpr (infoComplexity_spectralAvgErr_nor_le_abs hd hα hβ hp hε0)
      calc (3 / 4 : ℝ) * A ^ d
          ≤ (3 / 4 : ℝ) * gevreyTrace d α β p := mul_le_mul_of_nonneg_left h2 (by norm_num)
        _ ≤ (1 - ε ^ 2) * gevreyTrace d α β p := mul_le_mul_of_nonneg_right h34 htr_nn
        _ ≤ (infoComplexity (spectralAvgErr α β p) .nor ε d : ℝ) := h1
        _ ≤ (infoComplexity (spectralAvgErr α β p) cri ε d : ℝ) := hnor_le
    exact (Set.Ici_infinite (1 : ℕ)).mono hsub

end Papers.arxiv_2412_14791
